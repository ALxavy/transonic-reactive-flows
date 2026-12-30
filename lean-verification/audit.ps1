# Print kernel axioms for the selected main Lean theorems.
$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location -LiteralPath $here
& lake.exe env lean AxiomAudit.lean
exit $LASTEXITCODE
