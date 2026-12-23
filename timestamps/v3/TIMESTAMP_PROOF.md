# Cryptographic Timestamp Proof — paper_profinite-rigidity-cocompact-fuchsian-groups (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_profinite-rigidity-cocompact-fuchsian-groups (v3)`
- **Proof Package Generated:** `2026-12-23 12:40:58 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `fc751c1c39e6372274a1acf15e74b0078a5de71ebf8d96ddfa1c411c2380f2ba`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:40:55 UTC** (signed by DigiCert, serial `0x45D4651D5CEBD33C1BDA376EB57CAFAC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf` | 661,724 | `d4d76c722a4f9a1cc53f5906c5d67dd3a41206acd855eaec6171b04517f0ab18` |
| `profinite_rigidity_cocompact_fuchsian_groups_v3.tex` | 78,018 | `8824b2230428e26b92b032feda570bc6b419e298487f3c83b1787d68c87f3b16` |
| `profinite_rigidity_cocompact_fuchsian_groups_v3_source.zip` | 24,652 | `cb90dae827855d3bc8fafc9ce60abe8a1257fa5cabb7ab4de860e029af8c11cf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `fc751c1c39e6372274a1acf15e74b0078a5de71ebf8d96ddfa1c411c2380f2ba`) at **`2026-12-23 12:40:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf.tsr` certifies `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf` (SHA-256 `d4d76c722a4f9a1cc53f5906c5d67dd3a41206acd855eaec6171b04517f0ab18`) at **`2026-12-23 12:40:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `fc751c1c39e6372274a1acf15e74b0078a5de71ebf8d96ddfa1c411c2380f2ba`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf.ots` certifies `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf` (SHA-256 `d4d76c722a4f9a1cc53f5906c5d67dd3a41206acd855eaec6171b04517f0ab18`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25566237
- **GitHub:** https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25566237`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_profinite-rigidity-cocompact-fuchsian-groups (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf` and `profinite_rigidity_cocompact_fuchsian_groups_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
