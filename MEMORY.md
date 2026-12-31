# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  하나의 NP 언어가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  [고정한 NP 언어](research/proofs/universal-language.md)의 P 소속과
  `PeqNP`가 동치다. 이 등식의 부정도 NP에 속하면서 P 밖에 있는 한 언어의 존재와 동치다.
  [공동 충돌](research/proofs/single-language-tests.md)로 이를 표현했다.
- **검증**  [11차 재검사](verification/README.md)의 공개 정리 2,685개에 대한
  의존 그래프는 각각 6,158개 선언, 모든 안전한 선언을 포함한 확장 그래프는
  6,522개 선언이다. 참조한 공리는 0개다.
- **막힌 지점**  위 한 언어에서 각 예산의 충돌 검사가 영원히 거짓일 수 없음을
  보이지 못했다. [한 테이프의 이차 시간 하한](research/proofs/crossing-matrices.md)은
  P 언어에서도 실현된다.
- **다음 검사**  증인 길이와 상대 기계의 예산 중 어느 쪽을 먼저 고정하는지 구별한다.
  한 검증기와 한 언어가 공유할 수 있는 증인 길이를 분류한다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
