"""Fix missing Unicode mappings for Chinese TrueType subsets in XeTeX 2018.
Run with Python, pypdf and fonttools. The original PDF is read only.
"""
from pathlib import Path
from argparse import ArgumentParser
from fontTools.ttLib import TTFont
from pypdf import PdfWriter
from pypdf.generic import DecodedStreamObject, NameObject
import re

def mapping(font_path, face):
    font = TTFont(font_path,fontNumber=0)
    assert font['name'].getDebugName(6) == face
    result = {}
    for code, name in font.getBestCmap().items():
        if 0x20 <= code <= 0xffff:
            gid=font.getGlyphID(name)
            if 0x4e00<=code<=0x9fff or gid not in result:
                result[gid]=code
    font.close()
    return result

def make_cmap(values, face):
    output = [
        '/CIDInit /ProcSet findresource begin', '12 dict begin', 'begincmap',
        '/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def',
        f'/CMapName /{face}-UTF16 def', '/CMapType 2 def', '1 begincodespacerange',
        '<0000> <FFFF>', 'endcodespacerange'
    ]
    pairs = sorted(values.items())
    for start in range(0, len(pairs), 100):
        block = pairs[start:start+100]
        output.append(f'{len(block)} beginbfchar')
        output.extend(f'<{gid:04X}> <{code:04X}>' for gid, code in block)
        output.append('endbfchar')
    output.extend(['endcmap', 'CMapName currentdict /CMap defineresource pop', 'end', 'end'])
    stream = DecodedStreamObject()
    stream.set_data(('\n'.join(output)+'\n').encode('ascii'))
    return stream.flate_encode()

def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('source', type=Path, nargs='?', default=Path('main.pdf'))
    cli.add_argument('output', type=Path, nargs='?', default=Path('main-searchable.pdf'))
    cli.add_argument('--font', type=Path, default=Path('C:/Windows/Fonts/simhei.ttf'))
    args = cli.parse_args()
    assert args.output.resolve() != args.source.resolve()
    writer = PdfWriter(clone_from=args.source)
    paths={'SimHei':args.font, 'SimSun':args.font.parent/'simsun.ttc', 'DengXian':args.font.parent/'Deng.ttf'}
    for face, path in paths.items():
        fonts = {}
        for page in writer.pages:
            resources = page['/Resources'].get('/Font')
            if not resources:
                continue
            for font_ref in resources.get_object().values():
                font = font_ref.get_object()
                if str(font.get('/BaseFont','')).endswith('+'+face):
                    assert str(font['/Encoding']) == '/Identity-H'
                    fonts[font.indirect_reference.idnum] = font
        assert fonts,face
        cmap=mapping(path,face)
        for font in fonts.values():
            raw=font['/ToUnicode'].get_data()
            # Do not interpret the first two columns of a bfrange as a bfchar.
            pairs=re.findall(rb'(?m)^<([A-Fa-f0-9]{4})>[ \t]+<([A-Fa-f0-9]{4})>\s*$',raw)
            good=[(int(g,16),int(c,16)) for g,c in pairs if int(g,16) in cmap]
            assert good and all(cmap[g]==c or 0x2e80<=c<=0x2fdf for g,c in good), (face,good[:12])
        stream=writer._add_object(make_cmap(cmap,face))
        for font in fonts.values():
            font[NameObject('/ToUnicode')]=stream
        print(face,len(fonts),len(cmap))
    writer.write(args.output)

if __name__ == '__main__':
    main()
