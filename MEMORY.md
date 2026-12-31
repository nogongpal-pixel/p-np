# 연구 메모리

**P 대 NP는 미해결이며 연구와 커널 검증은 중단 상태다.** 2026-12-31 UTC 기준.
목표는 하나의 고정된 NP 언어가 어떤 결정론적 다항시간 기계로도 판정되지 않음을 보이는 것이다.

## 공개된 결과와 검증 범위

| 단계 | 현재 근거 | 확인 범위 |
| --- | --- | --- |
| 13차까지 | [검증 보고서](verification/README.md) · [정리 목록](verification/phase13.json) | 공개 정리 4,149개의 순수 커널 재검증을 마쳤다. 일반·격리 의존 그래프는 각각 8,846개 선언, 확장 그래프는 9,304개 선언이다. 격리 프로젝트의 선언 8,663개에서 공리 의존성은 0개였다. |
| 14차 | [공개 소스 3963ed3](https://github.com/nogongpal-pixel/p-np/commit/3963ed3074b6079c01df9a4481198660bfb1ee33) | 정리 4,477개를 대상으로 한 첫 격리 검사에서 프로젝트 선언 9,215개의 공리 의존성이 0개였다. 전체 재검증과 별도 복제본 대조 도중 중단했다. 14차 최종 보고서는 없다. |

- **13차** [계산 기록의 대각선 논증](research/proofs/trace-hardness.md)에서 P = NP를 가정하면
  단일 지수시간에 판정되면서 충분히 큰 모든 길이에서 지수 크기 회로가 필요한 언어가 존재한다.
  [한 검증기](research/proofs/witness-length-code.md)에서 증인 길이를 달리해 모든 NP 언어를 표현했다.
- **14차 무조건 결과** [`maximal`](PNP/PurePeak.lean)은 각 입력 길이에서 최소 회로 크기가 최대인 언어다.
  [`strict`와 `unconditional`](PNP/PurePeakSize.lean)에 따르면 길이 `n`에서 이 언어를 판정하는
  회로의 크기 `s`는 `2^n ≤ (n+6)s + n+3`을 만족한다. 따라서 `maximal`은 P/poly와 P에 속하지 않는다.
  **이 언어가 NP에 속하는지는 증명하지 못했다.**
- **14차 조건부 결과** P = NP이면 [`maximal`은 E에 속한다](PNP/PurePeakForm.lean).
  E는 `2^O(n)` 시간에 판정할 수 있는 언어의 집합이다.
  [희소 언어 결과](PNP/PurePeakSparse.lean)에서는 같은 가정 아래 주어진 다항식마다 그 회로 크기 상한을
  결국 넘어서는 희소 P 언어를 얻는다. 다항식에 따라 언어가 달라질 수 있다.

## 로컬에만 남은 초안

아래 경로는 이 작업 공간의 `.work/` 아래에 있다. GitHub에서 새로 복제하면 포함되지 않는다.
개별 컴파일이나 예비 검사까지만 진행했으며 13차 검증 수치에 포함되지 않는다.

| 단계 | 위치와 결과 | 미완료 사항 |
| --- | --- | --- |
| 15차 | `work-fifteen/PNP` 70개 모듈. 시간·회로 크기 변환과 `PureRegion.lean`의 `AlignedTransfer ↔ ¬PeqNP`를 정리했다. | 특정 구현 사이에서 `HasCover`가 보존된다는 조건 자체가 미증명이다. |
| 16차 | `work-sixteen/PNP` 128개 모듈. `PureLupanov.lean`에서 최대 회로 크기의 점근식 `2^n/n`을 다뤘다. `PureThree.lean`에서 `Anti.fixed`의 NP 완전성과 `¬PeqNP ↔ ¬InP Anti.fixed`를 보였다. | `Anti.fixed`가 P에 속하지 않음을 보여야 한다. 특정 구현에 대한 국소 증명 실패만으로는 부족하다. |
| 17차 | `work-seventeen/PNP` 80개 모듈. `PureCliqueNP.lean`, `PureCliqueThree.lean`, `PureCliqueDirect.lean`에서 클리크 언어의 단조성·NP 완전성과 NOT 게이트 수에 제한을 둔 회로 하한을 다뤘다. | NOT 게이트 수를 제한하지 않은 일반 회로 하한은 미증명이다. |

`direct_power`의 정확한 범위는 `r ≥ 16`, `d = (r+1)^12`, `k = 2r²+1`,
정점 수 `n ≥ (d+1)^h · d · k`이다. 길이 `n²+k`에서 크기 `k`인 클리크의 존재를 판정하고
NOT 게이트가 `h`개 이하인 회로에는 AND·OR 게이트가 적어도 `(r+1)^r`개 필요하다.

별도 작업 폴더에는 희소 언어 비용 추정 `max-referee/PNP/PurePeakTwice*`,
다수결 반복 `lupanov/PNP/PureStack*`, 부정 수 상한 `trace-bridge/PNP/PureFischer*`가 남아 있다.
각각의 완성도와 중복 여부를 확인한 뒤 통합해야 한다.

## 재개할 때의 순서

1. [하네스](harness/README.md)에서 Mathbox 11개, Lean 9개, ECC 332개를 확인한다.
   [작업 규칙](AGENTS.md)에 따라 원장과 [연구 기록](research/INDEX.md)을 읽는다. 중단 시점의 마지막 원장 이벤트는 `E000479`다.
2. 초안을 합치기 전에 14차 소스를 기준으로 [전체 커널 검증](README.md#재현)을 처음부터 다시 실행한다.
   새 복제본과 결과를 대조한 뒤 [확장 검사와 증명 묶음 재검사](verification/README.md)를 끝내고 보고서와 원장을 갱신한다.
3. 로컬 초안을 15차부터 순서대로 검토·통합하고 단계별로 검증한다.
4. 핵심 수학 과제는 [`Peak.separation`](PNP/PurePeak.lean)의 전제인
   **모든 E 언어가 각각 적어도 한 길이에서 최대 회로 비용에 못 미친다**는 명제를 증명하는 것이다.
   다른 충분조건은 `maximal ∈ NP` 또는 `Anti.fixed ∉ P`다. 세 조건 모두 미해결이다.
