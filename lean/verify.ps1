#requires -Version 7.2
[CmdletBinding(DefaultParameterSetName = 'Replay')]
param(
    [Parameter(ParameterSetName='Replay')][switch]$Refresh,
    [Parameter(ParameterSetName='Replay')][string]$LeanExe = 'lean',
    [Parameter(ParameterSetName='Replay')][string]$LibrarySearchPath = $env:LEAN_PATH,
    [Parameter(ParameterSetName='Digest', Mandatory)][switch]$HashesOnly
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$utf8 = [Text.UTF8Encoding]::new($false)
$root = [IO.Path]::GetFullPath($PSScriptRoot)
$work = Join-Path (Split-Path -Parent $root) 'work'
$build = Join-Path $work ('verify-' + [Guid]::NewGuid().ToString('N'))
$log = [Collections.Generic.List[string]]::new()
$modules = @(
    'ModularBoxes/Definitions', 'ModularBoxes/Interfaces', 'ModularBoxes/Witness'
    'ModularBoxes/Grid', 'ModularBoxes/RootDistance', 'ModularBoxes/ArchBounds'
    'Radical/Base', 'Radical/Plane', 'Radical/Basis'
    'Radical/Arcs', 'Radical/Tones', 'Radical/Parseval'
    'Radical/Variation', 'Radical/Sampling', 'PolySieve/Resultant'
    'PolySieve/CriticalValues', 'PolySieve/Pullback', 'PolySieve/RadicalBudget'
    'PolySieve/Weight', 'PolySieve/Rigidity', 'PolySieve/Projection'
    'PolySieve/Direction', 'PolySieve/Transport', 'PolySieve/Change'
    'PolySieve/Form', 'PolySieve/Height', 'PolySieve/BoxCount'
    'PolySieve/Lattice', 'PolySieve/Tiles', 'PolySieve/Growth'
    'PolySieve/Scale', 'PolySieve/Block', 'PolySieve/Dyadic'
    'PolySieve/Sieve', 'PolySieve/Inputs', 'PolySieve/LocalCount'
    'PolySieve/GlobalCount', 'PolySieve/Order', 'PolySieve/Padding'
    'PolySieve/CriticalLength', 'PolySieve/Probe', 'PolySieve/Congruence'
    'PolySieve/Progressions', 'PolySieve/StepSize', 'PolySieve/Shifted'
    'PolySieve/ShiftCluster', 'PolySieve/Corollary', 'PolySieve/Cubic'
    'PolySieve/Divisors', 'PolySieve/Products', 'PolySieve/Multiplicity'
    'PolySieve/BoxUpper', 'PolySieve/BoxLower', 'PolySieve/Box'
    'PolySieve/Excess', 'PolySieve/Obstruction', 'PolySieve/ProductPolynomial'
)
$audit = @(
    'ModularBoxes.reduction_interface_exact', 'ModularBoxes.curve_interface_exact'
    'ModularBoxes.reduction_witness', 'ModularBoxes.curve_witness'
    'ModularBoxes.near_root', 'ModularBoxes.arch_bound'
    'PolySieve.sylvester_identity', 'PolySieve.resultant_ne'
    'PolySieve.criticalRes_roots', 'PolySieve.criticalRes_ne'
    'PolySieve.critical_poly', 'PolySieve.deriv_order'
    'PolySieve.pullback_complex', 'PolySieve.pullback_rat'
    'PolySieve.resultant_integral_ne', 'PolySieve.critical_values'
    'PolySieve.radical_bound', 'PolySieve.CriticalData.rad_bound'
    'PolySieve.gcd_res', 'PolySieve.CriticalData.hit'
    'PolySieve.top_after_substitution', 'PolySieve.weight_rigidity'
    'PolySieve.piece_projection', 'PolySieve.projected_count'
    'PolySieve.weighted_projection', 'PolySieve.choose_direction'
    'PolySieve.transport_top', 'PolySieve.change_coordinates'
    'PolySieve.test_degree', 'PolySieve.test_height'
    'PolySieve.test_hit', 'PolySieve.count_on_equation'
    'PolySieve.eventual_box', 'RadicalSieve.Plane.shortest'
    'RadicalSieve.Plane.reduced_area', 'PolySieve.reduced_length'
    'PolySieve.lattice_box', 'PolySieve.width_area'
    'PolySieve.tile_count', 'PolySieve.eventual_regular'
    'PolySieve.scale_area', 'PolySieve.scale_gap'
    'PolySieve.repeated_value', 'PolySieve.block_count'
    'PolySieve.dyadic_bound', 'PolySieve.numerator_unique'
    'PolySieve.eventually_local', 'PolySieve.cluster_bound'
    'RadicalSieve.wave_integral', 'RadicalSieve.change_integral'
    'RadicalSieve.gallagher_sampling', 'PolySieve.signal_interval'
    'PolySieve.energy_interval', 'PolySieve.modulus_exact'
    'PolySieve.polynomial_exact', 'PolySieve.sample'
    'PolySieve.ratios_nonempty', 'PolySieve.ratios_bdd'
    'PolySieve.family_le', 'PolySieve.delta_upper'
    'PolySieve.theorem_one', 'PolySieve.pad_signal'
    'PolySieve.pad_energy', 'PolySieve.best_mono'
    'PolySieve.critical_term', 'PolySieve.proposition_three'
    'PolySieve.single_frequency', 'PolySieve.cluster_gain'
    'PolySieve.rational_hit', 'PolySieve.right_closed_class'
    'PolySieve.left_closed_multiples', 'PolySieve.lower_from_steps'
    'PolySieve.shifted_degree', 'PolySieve.avoiding_step'
    'PolySieve.shifted_cluster', 'PolySieve.shifted_eventual_input'
    'PolySieve.shifted_lower', 'PolySieve.corollary_two'
    'PolySieve.empty_delta', 'PolySieve.small_shift_example'
    'PolySieve.cubic_lower', 'PolySieve.cubic_upper'
    'PolySieve.cubic_limit', 'PolySieve.companion_eval'
    'PolySieve.companion_degree', 'PolySieve.companion_growth'
    'PolySieve.box_iff', 'PolySieve.box_definition'
    'PolySieve.rStar_exact', 'PolySieve.divisor_subpower'
    'PolySieve.multiplicity', 'PolySieve.box_comparison'
    'PolySieve.box_upper', 'PolySieve.product_fraction'
    'PolySieve.box_cluster', 'PolySieve.box_lower'
    'PolySieve.theorem_four', 'PolySieve.critical_excess'
    'PolySieve.hm_failure_power', 'PolySieve.hm_obstruction'
)
$sources = @($modules | ForEach-Object { "$_.lean" }) + @('Check.lean')
$inputs = $sources + @('.gitattributes', 'verify.ps1', 'lean-toolchain', 'README.md')
[string[]]$all = $inputs + @('logs/verify.log')
[Array]::Sort($all, [StringComparer]::Ordinal)
$manifest = Join-Path $root 'certs/files.sha256'

function Get-InputDigest([string]$File) {
    return (Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $root $File)).Hash.ToLowerInvariant()
}
function Write-CheckLine([string]$Line) {
    $log.Add($Line)
    Write-Host $Line
}
function Get-ManifestText {
    $rows = foreach ($file in $all) {
        "$(Get-InputDigest $file)  $file"
    }
    return ($rows -join [char]10) + [char]10
}
function Confirm-ReleaseFiles {
    $seen = @(Get-ChildItem -LiteralPath $root -File -Recurse -Force |
        ForEach-Object { [IO.Path]::GetRelativePath($root, $_.FullName).Replace('\','/') })
    $expected = $all + @('certs/files.sha256')
    if (Compare-Object -ReferenceObject $expected -DifferenceObject $seen -CaseSensitive) {
        throw 'Unexpected or missing file in the verification bundle.'
    }
    if (-not [String]::Equals($utf8.GetString([IO.File]::ReadAllBytes($manifest)), (Get-ManifestText), [StringComparison]::Ordinal)) {
        throw 'SHA-256 inventory mismatch.'
    }
    Write-Host "PASS $($all.Count) relative SHA-256 entries"
}

# A normal replay never replaces the supplied evidence.
if (-not $Refresh) { Confirm-ReleaseFiles }
if ($HashesOnly) { return }
if (-not $LibrarySearchPath) { throw 'Supply the dependency path for Mathlib 4.24.0.' }
$compiler = (Get-Command $LeanExe -CommandType Application | Select-Object -First 1).Source
$separator = [IO.Path]::PathSeparator
$prefixes = @('ModularBoxes', 'Radical', 'PolySieve')
$deps = @(foreach ($path in $LibrarySearchPath.Split($separator)) {
    if (-not $path) { continue }
    $item = [IO.Path]::GetFullPath($path)
    foreach ($name in $prefixes) {
        if ((Test-Path -LiteralPath (Join-Path $item $name)) -or
            (Test-Path -LiteralPath (Join-Path $item "$name.olean"))) {
            throw "Remove the prebuilt $name entry from the dependency path."
        }
    }
    $item
})
$envNames = @('LEAN_PATH', 'LEAN_NUM_THREADS', 'TMP', 'TEMP', 'TMPDIR')
$oldEnv = @{}
foreach ($key in $envNames) { $oldEnv[$key] = [Environment]::GetEnvironmentVariable($key) }
$oldOutput = [Console]::OutputEncoding
Push-Location -LiteralPath $root
try {
    [Console]::OutputEncoding = $utf8
    $OutputEncoding = $utf8
    $seen = @(Get-ChildItem -LiteralPath $root -File -Recurse -Force -Filter '*.lean' |
        ForEach-Object { [IO.Path]::GetRelativePath($root, $_.FullName).Replace('\','/') })
    if (Compare-Object -ReferenceObject $sources -DifferenceObject $seen -CaseSensitive) {
        throw 'Unlisted or missing source file.'
    }
    $before = @{}
    foreach ($file in $inputs) { $before[$file] = Get-InputDigest $file }
    $forbidden = '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|run_cmd|initialize|set_option)\b'
    foreach ($file in $sources) {
        $text = [IO.File]::ReadAllText((Join-Path $root $file))
        if ($text -cmatch $forbidden -or $text -cmatch '(?m)^\s*#(eval|reduce|exit)\b') {
            throw "Disallowed command in $file"
        }
    }
    Write-CheckLine "PASS source scan including comments ($($sources.Count) files)"
    $null = [IO.Directory]::CreateDirectory($work)
    $null = New-Item -ItemType Directory -Path $build
    foreach ($name in $prefixes) {
        $null = New-Item -ItemType Directory -Path (Join-Path $build $name)
    }
    $scratch = (New-Item -ItemType Directory -Path (Join-Path $build 'tmp') -Force).FullName
    $env:TEMP = $env:TMP = $env:TMPDIR = $scratch
    $env:LEAN_NUM_THREADS = '6'
    $env:LEAN_PATH = (@($build) + $deps) -join $separator
    $version = (& $compiler --version | Out-String).Trim()
    if ($LASTEXITCODE -ne 0 -or $version -notmatch '^Lean \(version 4\.24\.0,') {
        throw 'Lean 4.24.0 required.'
    }
    Write-CheckLine 'Lean 4.24.0, fresh build with --trust=0 -DwarningAsError=true'
    foreach ($name in $modules) {
        $file = "$name.lean"
        $output = Join-Path $build "$name.olean"
        $lines = @(& $compiler --trust=0 -DwarningAsError=true -o $output $file 2>&1)
        if ($LASTEXITCODE -ne 0 -or $lines.Count -ne 0 -or -not (Test-Path -LiteralPath $output)) {
            $lines | ForEach-Object { Write-Host $_ }
            throw "Compilation or diagnostic failure in $file"
        }
        Write-CheckLine "PASS $file"
    }
    $result = @(& $compiler --trust=0 -DwarningAsError=true Check.lean 2>&1 |
        ForEach-Object { $_.ToString() })
    if ($LASTEXITCODE -ne 0 -or ($result -match '(error|warning)(\([^)]*\))?:')) {
        $result | ForEach-Object { Write-Host $_ }
        throw 'Statement audit failed.'
    }
    $lists = @($result | Where-Object { $_ -match 'depends on axioms|does not depend on any axioms' })
    if ($lists.Count -ne $audit.Count) { throw 'Missing or extra kernel reports.' }
    for ($i = 0; $i -lt $audit.Count; $i++) {
        $expected = "'$($audit[$i])' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if (-not [String]::Equals($lists[$i], $expected, [StringComparison]::Ordinal)) { throw "Unexpected dependency list for $($audit[$i])" }
    }
    foreach ($line in $result) {
        if ($line -match '([a-zA-Z]:[\\/]|[\\/]Users[\\/]|[\\/]home[\\/]|[\w.-]+@[\w.-]+\.\w+)') {
            throw 'Unexpected path or identifier in diagnostics.'
        }
        $log.Add($line)
    }
    Write-CheckLine "PASS Check.lean ($($audit.Count) exact dependency lists)"
    foreach ($file in $inputs) {
        if ((Get-InputDigest $file) -cne $before[$file]) { throw "Input changed during replay $file" }
    }
    Write-CheckLine 'PASS all inputs stable'
    $record = ($log -join [char]10) + [char]10
    $logFile = Join-Path $root 'logs/verify.log'
    if ($Refresh) {
        $null = New-Item -ItemType Directory -Path 'logs', 'certs' -Force
        [IO.File]::WriteAllText($logFile, $record, $utf8)
        [IO.File]::WriteAllText($manifest, (Get-ManifestText), $utf8)
    } else {
        [IO.File]::WriteAllText((Join-Path $build 'replay.log'), $record, $utf8)
        if (-not [String]::Equals($record, $utf8.GetString([IO.File]::ReadAllBytes($logFile)), [StringComparison]::Ordinal)) {
            throw 'Fresh statement audit differs from the reference log.'
        }
    }
    Confirm-ReleaseFiles
} finally {
    Pop-Location
    [Console]::OutputEncoding = $oldOutput
    foreach ($key in $envNames) { [Environment]::SetEnvironmentVariable($key, $oldEnv[$key]) }
}
