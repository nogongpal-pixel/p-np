[CmdletBinding()]
param([switch]$Full)

$ErrorActionPreference = "Stop"
$pythonCommand = Get-Command -Name python.exe -CommandType Application -All -ErrorAction SilentlyContinue |
    Where-Object { $_.Source -notlike "*\WindowsApps\*" } |
    Select-Object -First 1
$msysPython = Join-Path -Path $env:SystemDrive -ChildPath "msys64\ucrt64\bin\python.exe"
if ($pythonCommand) {
    $pythonPath = $pythonCommand.Source
} elseif (Test-Path -LiteralPath $msysPython -PathType Leaf) {
    $pythonPath = $msysPython
} else {
    throw "Python 3.11+ is required. Use python -B tools/verify.py with a configured Python."
}
$arguments = @("-B", (Join-Path -Path $PSScriptRoot -ChildPath "verify.py"))
if ($Full) {
    $arguments += "--full"
}
& $pythonPath @arguments
exit $LASTEXITCODE
