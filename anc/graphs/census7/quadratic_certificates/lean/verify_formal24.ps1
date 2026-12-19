param([string]$MathlibPackages = ".lake/packages")
$ErrorActionPreference = "Stop"
Set-Location -LiteralPath $PSScriptRoot
if (!(Test-Path $MathlibPackages)) { throw "Mathlib package directory does not exist" }
$env:LEAN_PATH = "." + ";" + ((Get-ChildItem $MathlibPackages -Directory | ForEach-Object { "$($_.FullName)/.lake/build/lib/lean" }) -join ";")
$ids = @((Get-Content -LiteralPath ../graphs.json -Raw | ConvertFrom-Json).PSObject.Properties.Name | ForEach-Object { [int]$_ } | Sort-Object)
$modules = @("Reflect","Rows","Forms","Valid","Geometry","CertSupport")
$modules += @($ids | ForEach-Object { "Case$_" })
$modules += @("SharpSupport","SharpShapes","Sharp24","ExactBounds24","ScoreSupport","ScoreFast")
$modules += @($ids | ForEach-Object { "Score$_" })
$modules += "Exact24"
New-Item -ItemType Directory -Force formal24_logs | Out-Null
foreach ($name in $modules) {
    Write-Host "Building $name"
    & lean -s 65536 -o "$name.olean" "$name.lean" 2>&1 | Tee-Object -FilePath "formal24_logs/$name.log"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed: $name" }
}
$log = Get-Content formal24_logs/Exact24.log -Raw
foreach ($id in $ids) {
    $expected = "'G.exact$id' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if (!$log.Contains($expected)) { throw "Unexpected or missing axiom audit for G.exact$id" }
}
if ($log -match 'sorryAx|error:') { throw "Unexpected axiom or error" }
Write-Host "PASS: all 24 final theorems"
