$ErrorActionPreference="Stop"
Add-Type -Path (Join-Path $PSScriptRoot 'Sieve.cs') -CompilerOptions '/optimize+'
[Powers.Sieve]::Run($PSScriptRoot)
