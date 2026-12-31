# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  하나의 NP 언어가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  [시간 대각선](research/proofs/time-diagonal.md)으로 검증기 하나를 고정하고
  각 시간 제한을 넘는 NP 언어를 증명했다. [동시 충돌](research/proofs/suffix-collisions.md)과
  [검증기와 언어를 모두 고정한 분류](research/proofs/pruned-languages.md)를 보였다.
- **검증**  [12차 재검사](verification/README.md)의 공개 정리 3,017개에 대한
  의존 그래프는 각각 6,608개 선언, 모든 안전한 선언을 포함한 확장 그래프는
  6,973개 선언이다. 참조한 공리는 0개다.
- **막힌 지점**  시간 제한에 따라 증인 길이와 언어가 바뀐다. 일정한 길이의
  증인을 상대 예산 뒤에 정하면 P 언어에서도 같은 예산별 실패가 나타난다.
  하나의 고정 언어에 대한 [모든 예산의 충돌](research/proofs/single-language-tests.md)이 남았다.
- **다음 검사**  등식을 가정할 때 긴 계산 기록을 작은 회로로 표기하면 생기는
  결과를 확인한다. 입력을 바꾸지 않고 검증기를 하나로 고정할 수 있는지도 검사한다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
