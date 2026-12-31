# P 대 NP 연구 노트

검증하기 쉬운 모든 결정 문제가 결정론적 다항시간에도 풀리는지 묻는
[P 대 NP 문제](https://www.claymath.org/millennium/p-vs-np/)를 연구합니다.
여기서는 **P ≠ NP** 방향의 하한을 시도합니다.

**[현재 결론과 다음 단계](MEMORY.md)** · [연구 기록](research/INDEX.md) · [커널 검증](verification/README.md) ·
[스킬 설치와 검증](harness/README.md) · [작업 규칙](AGENTS.md)

## 읽는 법

P와 NP는 입력 길이 전체에 걸쳐 하나의 기계가 작동하는 균일 모형입니다.
크기 제한이 있는 회로에서는 길이마다 다른 회로를 허용합니다.
NP 언어 하나에 대해 모든 다항식 크기의 일반 회로를 배제하면
P ≠ NP가 따라옵니다. 단조 회로나 NOT 게이트가 제한된 회로에
대한 하한은 적용 범위를 따로 확인해야 합니다.

## 확인한 내용

- [계산 기록의 회로 하한과 단일 지수시간](research/records/2026-12-31-trace-hardness.md)에서
  `PeqNP`라면 단일 지수시간의 한 언어가 모든 큰 길이에서 지수 크기 회로를
  필요로 한다는 [조건부 정리](research/proofs/trace-hardness.md)를 증명했습니다.
  한 검증기로 입력을 바꾸지 않고 [모든 NP 언어](research/proofs/witness-length-code.md)를 표현했습니다.

- [증인 길이의 문턱과 시간 하한의 양화 순서](research/records/2026-12-31-certificate-width.md)에서
  하나의 검증기로 각 시간 제한에 맞춘 하한을 증명했습니다. 언어도 고정하면
  [모든 다항식 증인 길이에서의 분류](research/proofs/width-threshold.md)에 분리 문제 자체가 남습니다.

- [한 고정 언어의 판정과 공동 충돌](research/records/2026-12-31-universal-language.md)에서
  `PeqNP`와 그 언어의 P 소속이 동치임을 증명했습니다.
  분리에 필요한 조건을 [모든 후보가 함께 구별하지 못하는 두 단어](research/proofs/single-language-tests.md)로
  나타냈습니다. 그 조건의 성립 여부는 미해결입니다.

- [고정된 한 언어와 유한 검사의 동치](research/records/2026-12-31-window-witness.md)는
  검증기 목록 전체를 하나의 NP 언어에 담아 양방향을 증명합니다.
  [한 테이프 이차 시간 하한](research/proofs/crossing-matrices.md)을 만족하는 P 언어도 확인했습니다.
  [부정 수와 증인 지지집합](research/proofs/existential-inversions.md)의 정확한 기준은 총 크기 제한이 없는 경우입니다.

- [유한 범위 검사의 분리 조건](research/records/2026-12-31-finite-windows.md)에서 검증기 자원과 증인 길이 함수를
  고정한 채 모든 판정기 자원 한계에 대해 유한한 반례를 얻으면 P ≠ NP가 따라옴을 보였습니다.
  [검사식](research/proofs/finite-windows.md)의 양화 순서가 중요합니다.
  [부정 게이트와 증인 지지집합](research/proofs/negations-and-support.md)에 대한 하한도 검증했습니다.

- [증인 길이와 예측의 한계](research/records/2026-12-30-projected-verifiers.md)에서
  원래 함수족의 정확한 검증에는 약 $3n/4$비트 이상의 증인이 필요함을 보였습니다.
  같은 회로 하한을 만족하면서 NP 언어의 예측까지 배제하는 두 번째 함수족을 만들었습니다.

- [한 층에서의 근사 하한](research/proofs/layer-discrepancy.md)은 단조 함수족 하나가
  어떤 다항식 크기의 일반 회로와도 최대 무게층에서 거의 절반만 일치함을 보입니다.
  [NP 예측 조건](PNP/PureBalanceAgreement.lean)과 [증인 목록 하한](PNP/PureBalanceWitnesses.lean)을
  분리해 확인했습니다. 이 함수족이 NP에 속하는지는 알 수 없습니다.

- [기계와 검증기의 Lean 정리](PNP/PureVerifier.lean)에서
  `PathWitness → ¬PeqNP`를 증명했습니다. [기계 모형과 가정](research/proofs/machine-criterion.md)을
  먼저 읽으면 아직 증명되지 않은 `PathWitness`가 무엇인지 확인할 수 있습니다.
- [조건부 하한과 역방향](research/proofs/intervals.md)에서 긴 비교 경로의 존재가
  왜 일반 회로 하한만큼 강한 조건인지 설명합니다.
- [정수 가중치를 쓴 역방향 증명](research/proofs/constructive-converse.md)에서는
  하나의 단조 NP 언어에 대해 어려운 길이와 반복 가능한 표본 쌍의 동치를
  Lean으로 검증했습니다. [한 번의 비교](PNP/PureSingle.lean)로 얻는 하한의
  범위도 따로 확인했습니다.
- [임의의 NP 언어를 단조화하는 기계](research/proofs/monotone-lift.md)에서는
  검증기를 실제로 구성했습니다. 새 언어에 대한 회로를 원래 언어의
  회로로 옮길 때 추가되는 게이트는 원래 입력의 비트 수 이하입니다.
- [6변수 반례와 주소 함수](research/proofs/witnesses.md)는 두 계산법이
  언제 달라지는지 작은 예로 보여 줍니다.
- [단조성과 표본 하한](research/proofs/marked-steps.md)에서는 선형시간 기계로
  단조성 가정의 필요성을 보였고, 각 하강 단계에서 작은 목록으로 표본을
  덮을 수 없음을 증명했습니다.
- [문헌 기록](research/sources.md)과 [자체 검토](research/reviews/2026-12-30-first-circuit-audit.md)에
  외부 가정과 자체 증명의 범위를 표시했습니다.
- [커널 검증 절차](verification/README.md)는 공리 허용 목록을 비운 상태에서
  확인한 정리와 명시적인 가정을 나열합니다. **P 대 NP 문제는 미해결입니다.**

## 재현

Python 3.11 이상과 Git을 사용합니다. Lean은 `lean-toolchain`에 고정했습니다.
새 컴퓨터에서는 아래 설치 단계를 한 번 실행하세요. 설치된 프로젝트에서는
두 번째 줄부터 실행하면 됩니다.

```sh
python tools/skills.py restore
python -B tools/verify.py --full
python -B tools/kernel_check.py --complete --fresh
python -B .agents/skills/research-state/scripts/research_state.py --root . handoff --goal P_NE_NP --check
```

Windows에서는 스킬을 설치한 뒤 `.\tools\verify.ps1 -Full -Kernel -Fresh` 한 번으로
일반 검사와 두 빌드의 순수 커널 검증을 함께 실행할 수 있습니다.
[Lean4Lean을 별도 빌드](verification/README.md)했다면
`-Lean4Lean .work/lean4lean-4.36/.lake/build/bin/lean4lean.exe`도 추가할 수 있습니다.
이후 [격리 프로젝트의 안전한 선언 전체를 별도 검사하고 증명 파일을 보관](verification/README.md)할 수 있습니다.
원장 검사는 증거 파일의 변경과 의존 관계를 확인합니다.
수학적 결론을 평가할 때는 해당 증명, 가정, 검증 범위도 함께 읽어 주세요.
