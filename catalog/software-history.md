# Software contribution history

The public record through 2026-12-05 includes 53 pull requests by sarveshkapre in these 17 repositories. 42 merged, 10 closed without merge and 1 remained open. Each merged row links the recorded merge commit.

The [research catalog](README.md) counts scientific claims. The [research-community submission history](submissions.md) covers Left to Solve, Crypto Conjura and P=NP OpenGOAT. This register covers QARK and software in sarveshkapre’s repositories through discoveries PR #2. [Source data](../data/software-submissions.json)

## linkedin/qark

Kapre contributed static Android application checks for permission handling, WebView settings, external storage, logging and hardcoded credentials. His merged changes also revised certificate-validation and random-seed checks and documented test coverage. These records establish contributions to LinkedIn’s existing QARK project. The checks identify patterns for review. Their detection accuracy was not measured in this archive. In the project’s issue discussions, Kapre explained why the team left severity ratings to the reviewer and asked for a sample application to distinguish report-rendering problems across environments. [Severity-rating decision](https://github.com/linkedin/qark/issues/85#issuecomment-322909244) · [Report triage](https://github.com/linkedin/qark/issues/102#issuecomment-322876413). He also suggested an absolute path for a working-directory problem and reported that benchmark-driven changes had merged. The benchmark discussion records the maintainer’s account of coverage. [Path diagnosis](https://github.com/linkedin/qark/issues/54#issuecomment-322908065) · [Benchmark discussion](https://github.com/linkedin/qark/issues/90#issuecomment-322908417) · [Merge follow-up](https://github.com/linkedin/qark/issues/90#issuecomment-322915812).

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2017-06-27 | [#88 Added 4 plugins, onReceivedSslError and SecureRandom check](<https://github.com/linkedin/qark/pull/88>) | Closed without merge |
| 2017-06-27 | [#89 Added new plugins and updated modules](<https://github.com/linkedin/qark/pull/89>) | Merged [2017-08-01](<https://github.com/linkedin/qark/commit/944c274fa86d73b8f0ea469a79765fea3c97372c>) |
| 2017-07-27 | [#91 Access control plugin](<https://github.com/linkedin/qark/pull/91>) | Closed without merge |
| 2017-07-27 | [#92 Task affinity plugin](<https://github.com/linkedin/qark/pull/92>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/bb071b21fe5931f6e08bef87dca51d199967e913>) |
| 2017-07-27 | [#93 External storage plugin](<https://github.com/linkedin/qark/pull/93>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/6410e4a85383b6e1234e4dca530130dd709a2780>) |
| 2017-07-27 | [#94 Pending intent](<https://github.com/linkedin/qark/pull/94>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/9d347e7a779324b7ebd7548ad88451d2f74e447a>) |
| 2017-07-28 | [#95 Webview checks plugin](<https://github.com/linkedin/qark/pull/95>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/36ff6a07f0615b7f4dd3e8dd9a38a53ff1d7246e>) |
| 2017-07-28 | [#96 Insecure functions plugin](<https://github.com/linkedin/qark/pull/96>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/78a5f1ae0029f256b7a972dd28aa08175cddbf32>) |
| 2017-07-28 | [#97 Dynamically loading code](<https://github.com/linkedin/qark/pull/97>) | Closed without merge |
| 2017-08-01 | [#98 Access control plugin](<https://github.com/linkedin/qark/pull/98>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/e096e9218fcd9d256babfc71c469e7e4f6c4514c>) |
| 2017-08-02 | [#99 Plugin issues](<https://github.com/linkedin/qark/pull/99>) | Merged [2017-08-02](<https://github.com/linkedin/qark/commit/fb304e8eccef225e475a442eaed9c890b5841a9e>) |
| 2017-08-04 | [#101 Logging plugin](<https://github.com/linkedin/qark/pull/101>) | Closed without merge |
| 2017-08-11 | [#104 Detect logs](<https://github.com/linkedin/qark/pull/104>) | Merged [2017-08-14](<https://github.com/linkedin/qark/commit/bbdbd28f26c99e16988f77540dcd35f530e6d0e3>) |
| 2017-08-14 | [#105 Disabled verbose logging](<https://github.com/linkedin/qark/pull/105>) | Closed without merge |
| 2017-08-14 | [#106 Disable excess logging](<https://github.com/linkedin/qark/pull/106>) | Merged [2017-08-15](<https://github.com/linkedin/qark/commit/5f191067683bb53264c4a12857a52545696243ab>) |
| 2017-08-15 | [#107 Tabs 2 spaces](<https://github.com/linkedin/qark/pull/107>) | Merged [2017-08-18](<https://github.com/linkedin/qark/commit/b3975cac5b7e514a0a735e852e87ef568eab230a>) |
| 2017-08-15 | [#109 Hardcoded secrets](<https://github.com/linkedin/qark/pull/109>) | Merged [2017-10-26](<https://github.com/linkedin/qark/commit/da89196751aa75cbf521f398144643f00942fe20>) |
| 2017-08-16 | [#110 Api plugin](<https://github.com/linkedin/qark/pull/110>) | Closed without merge |
| 2017-08-17 | [#113 Feature to stop Qark after decompilation](<https://github.com/linkedin/qark/pull/113>) | Merged [2017-10-26](<https://github.com/linkedin/qark/commit/dbe9a698f544b940f9d45619f0aac4fd04b8d1b4>) |
| 2017-08-17 | [#114 Modified TESTING.md file](<https://github.com/linkedin/qark/pull/114>) | Merged [2017-08-18](<https://github.com/linkedin/qark/commit/71523e966a9cc1b4615279d629de78b135bcf63e>) |
| 2017-08-18 | [#115 Support for JSON and XML output](<https://github.com/linkedin/qark/pull/115>) | Closed without merge |
| 2018-04-02 | [#216 Qark report](<https://github.com/linkedin/qark/pull/216>) | Closed without merge |
| 2018-04-02 | [#217 Qark report](<https://github.com/linkedin/qark/pull/217>) | Closed without merge |

## sarveshkapre/agent-swarm-control-panel

Added dashboard and launchpad views. The separate persistence and regression-test proposal closed without merging.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 Fix persistence hydration + add regression tests](<https://github.com/sarveshkapre/agent-swarm-control-panel/pull/1>) | Closed without merge |
| 2026-02-02 | [#2 Add growth momentum dashboard and launchpad cards](<https://github.com/sarveshkapre/agent-swarm-control-panel/pull/2>) | Merged [2026-02-02](<https://github.com/sarveshkapre/agent-swarm-control-panel/commit/486d590dcf41eca9306489f989b4c640b17ac904>) |

## sarveshkapre/ai-headshot-studio

Merged offline interface behavior and image-orientation handling.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: offline-first UX + EXIF orientation](<https://github.com/sarveshkapre/ai-headshot-studio/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/ai-headshot-studio/commit/abf2b829c95b157f6cbdd0ccfeaaa065f576f938>) |

## sarveshkapre/cli-tui-starter

Merged a responsive terminal layout and adaptive help.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: responsive TUI layout and adaptive help](<https://github.com/sarveshkapre/cli-tui-starter/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/cli-tui-starter/commit/9f231761f50b0281178bf907079b7caa9bc796b8>) |

## sarveshkapre/csp-doctor

Added standard-input parsing of Content-Security-Policy headers and expanded policy diagnostics. The patch includes tests for header-line parsing and the warning for a missing frame-ancestors directive.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: stdin input, richer analysis, and nicer CLI output](<https://github.com/sarveshkapre/csp-doctor/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/csp-doctor/commit/5b385116c79fd5629b3ef1c7df217dc4520283af>) |

## sarveshkapre/cve-risk-mcp

Added optional FIRST Exploit Prediction Scoring System data, bounded caches and a ranked patch list. The tests cover priority changes and the patch-list interface. The records establish implementation and leave deployment effectiveness unmeasured.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 Add EPSS enrichment + patch-first recommendations](<https://github.com/sarveshkapre/cve-risk-mcp/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/cve-risk-mcp/commit/8f53bbf89fbd7784644c601ee8fccb89c81bad8f>) |

## sarveshkapre/devex-agent

Added per-endpoint examples to the documentation.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: add per-endpoint curl examples](<https://github.com/sarveshkapre/devex-agent/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/devex-agent/commit/78d744f9824a135061cc6012ee16627aaf6fdbd2>) |

## sarveshkapre/discoveries

The first two catalog updates indexed public circle and Model Atlas results and archived the three exponent-order proofs and two tests for trinomial cubes.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-12-05 | [#1 Index public seven-person circle results and Model Atlas measurements](<https://github.com/sarveshkapre/discoveries/pull/1>) | Merged [2026-12-05](<https://github.com/sarveshkapre/discoveries/commit/f796a4b3a852b83b8f33855d29b1933d27e82747>) |
| 2026-12-05 | [#2 Record three exponent orderings and two counterexamples for trinomial cubes](<https://github.com/sarveshkapre/discoveries/pull/2>) | Merged [2026-12-05](<https://github.com/sarveshkapre/discoveries/commit/de510b9808b74c3daf307b46852f3094d6317138>) |

## sarveshkapre/embeddb

Added table inspection to the API and command-line interface.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: add table introspection APIs and CLI](<https://github.com/sarveshkapre/embeddb/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/embeddb/commit/50c7d78b8cd6d52e9b53353b07a6c5dfadf705c2>) |

## sarveshkapre/google-workspace-synth

Merged snapshot export and import and extended the enterprise workspace generation profiles.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 Add snapshot export/import](<https://github.com/sarveshkapre/google-workspace-synth/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/google-workspace-synth/commit/666a47f5d75579f83a43f579030cbc3f23ffe124>) |
| 2026-02-02 | [#2 Expand enterprise seeding profiles](<https://github.com/sarveshkapre/google-workspace-synth/pull/2>) | Merged [2026-02-02](<https://github.com/sarveshkapre/google-workspace-synth/commit/e6f5664fb120fdee5a1266960c52932463982ab8>) |

## sarveshkapre/jwt-workbench

Added a browser interface for working with tokens and key material and then revised its styling.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 Add jwt.io-style web UI and key-material helpers](<https://github.com/sarveshkapre/jwt-workbench/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/jwt-workbench/commit/98658886e1e74c9375a0d3b1a38e38c1bc46c08d>) |
| 2026-02-01 | [#2 Refresh JWT Workbench web UI styling](<https://github.com/sarveshkapre/jwt-workbench/pull/2>) | Merged [2026-02-01](<https://github.com/sarveshkapre/jwt-workbench/commit/d801bb5e9c7dd6717d0dac2c3d43e8bd482cdd8e>) |

## sarveshkapre/notion-workspace-synth

Merged workspace statistics and homepage changes, an enterprise synthetic workspace generator, and a CLI workflow connecting Notion and Entra.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: add homepage, stats, and list totals](<https://github.com/sarveshkapre/notion-workspace-synth/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/notion-workspace-synth/commit/f5f66eedc6abb38cf77eddf6d2bbd6ae10e0ead7>) |
| 2026-02-02 | [#2 Add enterprise synthetic workspace generator CLI](<https://github.com/sarveshkapre/notion-workspace-synth/pull/2>) | Merged [2026-02-02](<https://github.com/sarveshkapre/notion-workspace-synth/commit/807381ee943fd5db047061c09f1bf545cc7edb4a>) |
| 2026-02-03 | [#3 Add real Notion + Entra CLI workflow](<https://github.com/sarveshkapre/notion-workspace-synth/pull/3>) | Merged [2026-02-03](<https://github.com/sarveshkapre/notion-workspace-synth/commit/a47eb84f87e95a77e18f8f769b10affe2a61df4f>) |

## sarveshkapre/pcap-inspector

Added extraction of TLS server names and application-protocol negotiation metadata from saved packet captures. The change includes a regression test for server-name extraction.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 feat: extract TLS SNI/ALPN and support --out -](<https://github.com/sarveshkapre/pcap-inspector/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/pcap-inspector/commit/f6239fadac184826b9829f87aeff62fb8eb31c93>) |

## sarveshkapre/secretive-x

A separate repository records safeguards for deletion and FIDO2 diagnostics. Its pull request has a different history from the nine changes to secretiveX.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 Safer delete + doctor FIDO2 support + Click pin](<https://github.com/sarveshkapre/secretive-x/pull/1>) | Merged [2026-02-01](<https://github.com/sarveshkapre/secretive-x/commit/25f62b9e99812deb213f985ef079a3d4c75d0614>) |

## sarveshkapre/secretiveX

The merged changes introduced configurable waits for signing and client responses, counters and reporting for timeouts, and JSON benchmark output. The change history supplies implementation evidence. It gives no independent throughput measurement.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-05 | [#1 Add high-concurrency tuning guide](<https://github.com/sarveshkapre/secretiveX/pull/1>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/52f23b5b9e26b947175b483e46bbb16e24efdc4e>) |
| 2026-02-05 | [#2 Add sign timeout for overloaded queues](<https://github.com/sarveshkapre/secretiveX/pull/2>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/b809b631fd01867d419a3b58367f9fe9bf62cad6>) |
| 2026-02-05 | [#3 Add compact JSON output to bench](<https://github.com/sarveshkapre/secretiveX/pull/3>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/d0f70cd4fd35609059516251819baf1a81efeb0e>) |
| 2026-02-05 | [#4 Document sign timeout tuning](<https://github.com/sarveshkapre/secretiveX/pull/4>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/3f022eb350997f4cc661aebf653d663f300aa46c>) |
| 2026-02-05 | [#5 Add bench response timeouts](<https://github.com/sarveshkapre/secretiveX/pull/5>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/dd3e42701374e2222a4fda57a09737f96c61dcee>) |
| 2026-02-05 | [#6 Add response timeouts to client](<https://github.com/sarveshkapre/secretiveX/pull/6>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/34886c93eff01df1c378bd846d36ac90c41a132b>) |
| 2026-02-05 | [#7 Log periodic sign timeouts](<https://github.com/sarveshkapre/secretiveX/pull/7>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/9fc2a142657039a578a23cff8f5684ee022a8c4e>) |
| 2026-02-05 | [#8 Include response timeout in bench JSON](<https://github.com/sarveshkapre/secretiveX/pull/8>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/a7892ef3ed66a4d3ea30c8c95691daa60c724e98>) |
| 2026-02-05 | [#9 Make watch debounce configurable](<https://github.com/sarveshkapre/secretiveX/pull/9>) | Merged [2026-02-05](<https://github.com/sarveshkapre/secretiveX/commit/e482442f79190df67dfd989a64c7dcaa7b41bfe1>) |

## sarveshkapre/slack-workspace-synth

Extended synthetic workspaces to include direct and multiparty direct messages and channel membership.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-02 | [#1 Add enterprise DM/MPDM generation and channel membership support](<https://github.com/sarveshkapre/slack-workspace-synth/pull/1>) | Merged [2026-02-02](<https://github.com/sarveshkapre/slack-workspace-synth/commit/740393d0c5135dd050bc3b8ac54da526e4a731c0>) |

## sarveshkapre/subdomain-scout

An open change proposed input and output improvements for a domain-inventory utility.

| Opened | Pull request | Outcome |
| --- | --- | --- |
| 2026-02-01 | [#1 Concurrent scans + stdout piping + filtering](<https://github.com/sarveshkapre/subdomain-scout/pull/1>) | Open |
