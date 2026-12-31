# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  하나의 NP 언어가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  [9차 검토](research/records/2026-12-31-finite-windows.md)에서 검증기 자원 $e$와 증인 길이 코드 $k$를
  먼저 고정한 뒤, 각 판정기 자원 $d$에 대해 모든 창에서 [검사값](research/proofs/finite-windows.md)이
  0인 경우를 배제하면 `¬PeqNP`가 따라옴을 보였다. NP 언어 하나의 하한은 이 조건을 함의한다.
- **검증**  [9차 검사](verification/README.md)에서 공개 정리 1,555개와 그 의존 관계를 포함한
  그래프의 선언 3,861개, 격리 프로젝트의 안전한 선언 전체를 포함한 확장 그래프의
  선언 4,105개를 확인했다. 참조된 공리는 0개다.
- **막힌 지점**  모든 $d$를 이기는 고정된 $e,k$의 존재는 증명하지 못했다.
  [유한 목록을 본 뒤 언어를 고르는 방법](research/proofs/clocked-diagonals.md)은 P 언어도 통과한다.
- **다음 검사**  시간 제한에서 읽은 출력으로 모든 검증기를 전체 언어로 만들고
  유한하게 결합하면 위 조건으로부터 이중부정 없이 단일 언어의 하한이 따르는가?

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
