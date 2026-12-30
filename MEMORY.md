# 연구 메모리

**P_NE_NP · 미해결** — [Clay 문제 설명](https://www.claymath.org/millennium/p-vs-np/)

- **목표**  NP 언어 하나가 모든 결정론적 다항시간 기계의 범위를 벗어남을 보인다.
- **현재 결론**  [단조화와 회로 변환](research/proofs/monotone-lift.md)을 통해
  `PathWitness`와 어려운 길이를 갖는 임의의 NP 언어의 존재가 동치임을
  확인했다. `NegativeWitness`는 일반 다항식 크기 회로가 없는 NP 언어의
  존재와 동치다. 두 버전 모두 [기계 모형의 분리](research/proofs/machine-criterion.md)에 충분하다.
- **검증**  [6차 공개 정리 563개](verification/README.md)의 의존 선언 1,827개를
  두 빌드에서 두 형식으로 검사했다. 공리는 0개다. `Init` 격리 빌드에서
  프로젝트가 추가한 선언 1,460개도 전수 검사했다.
- **막힌 지점**  회로 하한과 NP 검증기를 동시에 갖는 언어의 존재가 미해결이다.
- **다음 검사**  큰 무게 층의 표본을 둘로 나눠 반복 비교가 가능한 단조 함수를
  직접 구성한다. 그 함수의 계산 비용과 증인 검증에 필요한 조건을 따로 확인한다.

[기록 색인](research/INDEX.md) · [재현 명령](README.md) · [작업 규칙](AGENTS.md)
