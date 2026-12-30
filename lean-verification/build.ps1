# Build with the Lean toolchain selected by lean-toolchain.
$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
if (-not $env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '1' }
Set-Location -LiteralPath $here
& lake.exe --log-level=error build
exit $LASTEXITCODE
