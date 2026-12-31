# 순수 커널 검증을 재현하는 법

**검증 범위**는 명시적으로 고른 정리와 그 정리들이 참조하는 선언입니다.
정리의 가정은 그대로 남습니다. 정리가 언급하는 모든 대상이 존재한다는 주장이나
P 대 NP 문제의 해결 여부를 검사하는 절차는 아닙니다.

## 13차 검증

[공개 정리 4,149개](phase13.json) · [두 빌드](phase13-report.json) · [확장 검사](phase13-all.json) ·
[검사한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/9576501a2145039d72211f7e310baf481faf4a87)

[계산 기록의 회로 하한과 단일 지수시간](../research/records/2026-12-31-trace-hardness.md)에 대한 검사다.
일반 빌드와 `Init` 격리 빌드의 의존 그래프는 각각 8,846개 선언이다. 새 환경에서
임포트 전체를 재검사했고 Lean4Lean으로 일반 480개, 격리 478개 모듈을 확인했다.
격리 프로젝트의 선언 8,663개에서 공리를 참조하지 않았다. 실행용 보조 선언
112개를 제외한 안전한 선언 8,551개와 라이브러리를 합친 확장 그래프는 9,304개 선언이다.

## 12차 검증

[공개 정리 3,017개](phase12.json) · [두 빌드](phase12-report.json) · [확장 검사](phase12-all.json) ·
[검사한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/888cb099f40be307833f8e9d33646212c75611c4)

[증인 길이의 문턱과 시간 하한의 양화 순서](../research/records/2026-12-31-certificate-width.md)에 대한 검사다.
일반 빌드와 `Init` 격리 빌드의 의존 그래프는 각각 6,608개 선언이다. 새 환경에서
임포트 전체를 재검사했고 Lean4Lean으로 일반 324개, 격리 322개 모듈을 확인했다.
격리 프로젝트의 선언 6,365개에서 공리를 참조하지 않았다. 실행용 보조 선언
98개를 제외한 안전한 선언 6,267개와 라이브러리를 합친 확장 그래프는 6,973개 선언이다.

## 11차 검증

[공개 정리 2,685개](phase11.json) · [두 빌드](phase11-report.json) · [확장 검사](phase11-all.json) ·
[검사한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/98e4a3aa11819ba4f34710955abd171dccd0812e)

[고정 언어와 공동 충돌](../research/records/2026-12-31-universal-language.md)을 추가했다.
일반 빌드와 `Init` 격리 빌드의 의존 그래프는 각각 6,158개 선언이다. 새 환경에서
임포트 전체를 재검사했고 Lean4Lean으로 일반 276개, 격리 274개 모듈을 확인했다.
격리 프로젝트의 선언 5,913개에서 공리를 참조하지 않았다. 실행용 보조 선언
97개를 제외한 안전한 선언 5,816개와 라이브러리를 합친 확장 그래프는 6,522개 선언이다.

## 10차 검증

[공개 정리 2,054개](phase10.json) · [두 빌드](phase10-report.json) · [확장 검사](phase10-all.json) ·
[검증한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/e2a38dae8193331e0ceb3953684da3e8911b7376)

[유한 검사에서 한 NP 언어를 얻는 증명](../research/records/2026-12-31-window-witness.md)을 추가했다.
의존 그래프마다 4,969개 선언을 검사했다. 새 환경에서 임포트 전체를 재검사했고
Lean4Lean으로 일반 198개, 격리 196개 모듈을 확인했다. 격리 프로젝트의 선언
4,637개에서 공리를 참조하지 않았다. 실행용 정의 81개를 제외한 안전한 선언
4,556개를 라이브러리와 합친 확장 그래프에서 5,248개 선언을 확인했다.

## 9차 검증

[공개 정리 1,555개](phase9.json) · [두 빌드](phase9-report.json) · [확장 검사](phase9-all.json) ·
[검증한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/53add5d8bdec5057861cdfddcaa87e56da3dc93c)

[유한 구간과 자원](../research/records/2026-12-31-finite-windows.md)을 추가했다.
일반 빌드와 `Init` 격리 빌드에서 각각 3,861개 선언을 확인했다.
두 빌드의 `--fresh` 검사를 통과했고 Lean4Lean으로 일반 145개, 격리 143개 모듈을 확인했다.
격리 프로젝트의 선언 3,493개에 공리 의존성이 없었다. 실행용 보조 정의 69개를 제외한
안전한 선언 3,424개를 기초 라이브러리와 함께 검사한 확장 그래프의 선언 수는 4,105개다.
세 그래프와 각각의 생성자 버전을 ZIP에서 다시 검사하고 재컴파일했다.

## 8차 검증

[공개 정리 914개](phase8.json) · [두 빌드](phase8-report.json) · [확장 검사](phase8-all.json) ·
[검증한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/f54bbf05d7c0be3575e3215cb2e71f4cab7610b8)

[증인 길이와 예측 한계](../research/proofs/projected-verifiers.md) 및
[중복 반례와 자체 검토](../research/records/2026-12-30-projected-verifiers.md)를 추가했다.
일반 빌드와 `Init` 격리 빌드의 공개 정리 그래프는 각각 2,400개 선언이다.
두 빌드 모두 `--fresh`를 통과했고 Lean4Lean으로 일반 87개, 격리 85개 모듈을 확인했다.

격리 프로젝트의 선언 2,039개에 공리 의존성이 없었다. 이 중 실행용 보조 정의
44개를 제외한 안전한 선언 1,995개와 기초 라이브러리를 포함한 확장 그래프에는
선언 2,573개가 있다. 별도 경로에 압축을 풀어 여섯 그래프의 검사와 재컴파일을 재현했다.

## 7차 검증

[공개 정리 703개](phase7.json) · [두 빌드](phase7-report.json) · [확장 검사](phase7-all.json) ·
[검증한 Lean 소스](https://github.com/nogongpal-pixel/p-np/tree/645159400228364cccd9e94dc1664941e54ce3c8)

[가장 큰 무게층의 근사 하한](../research/proofs/layer-discrepancy.md)을 포함한다.
공개 정리의 의존 선언 2,049개가 기본 빌드와 `Init` 격리 빌드에서 각각 두 형식으로
통과했다. 두 빌드 모두 `--fresh`를 통과했고 Lean4Lean으로 기본 67개, 격리 65개
모듈을 확인했다. [재현과 반례 검토](../research/records/2026-12-30-layer-discrepancy.md)에 적용 범위를 적었다.

격리 프로젝트 선언 1,695개에 대해 공리 의존성을 조회했다. 실행용 보조 정의
44개를 제외한 안전한 1,651개 전부를 확장 그래프에서 독립적으로 재검사했다.
기초 라이브러리까지 포함한 확장 그래프는 2,222개 선언이고 공리는 0개다.
기존 공개 정리의 그래프를 포함하므로 두 개수를 합산하지 않는다.

## 6차 검증

[검사 대상 563개](phase6.json) · [실제 결과](phase6-report.json) ·
[검증한 소스 버전](https://github.com/nogongpal-pixel/p-np/tree/340bd8b18857b234b0244a66c628cb9d316e283f)

임의의 NP 언어를 단조 NP 언어로 옮기는 [한 테이프 검증기](../research/proofs/monotone-lift.md)를
포함합니다. 두 빌드의 각 표현에서 선언 1,827개, 공리 0개를 확인했습니다.
격리 빌드에 추가된 선언 1,460개, 두 빌드에서 임포트한 안전한 선언과 기본 52개,
격리 50개 모듈도 재검사했습니다. [자체 검토](../research/records/2026-12-30-monotone-lift.md)에
전역 이름의 차이를 바로잡은 과정과 가정의 범위를 기록했습니다.

## 5차 검증

[검사 대상 389개](phase5.json) · [실제 결과](phase5-report.json) ·
[검증한 소스 버전](https://github.com/nogongpal-pixel/p-np/tree/31d6f6d05838299970f4fb9b68ad1cc25d5768b7)

[정수 가중치와 역방향 증명](../research/proofs/constructive-converse.md)을 포함합니다.
두 빌드에서 각각 공개 정리 389개가 참조하는 선언 1,403개를 확인했습니다.
두 표현 모두 공리 0개입니다. `Init` 분리 빌드에서 프로젝트 선언 1,042개도
전수 검사했습니다. 임포트 재검사와 Lean4Lean 검사도 기본 빌드 34개 모듈과
분리 빌드 32개 모듈에 대해 통과했습니다.
[자체 검토](../research/records/2026-12-30-constructive-converse.md)에
존재 명제와 이중 부정의 차이를 기록했습니다.

## 4차 검증

[검사 대상 271개](phase4.json) · [실제 결과](phase4-report.json) ·
[검증한 소스 버전](https://github.com/nogongpal-pixel/p-np/tree/9a3903470cd68b68e5250c9ab26e07a560d25139)

이 단계부터 분리 빌드의 `PNP.Pure` 아래 공개 정리를 전부 수집합니다.
[단조성을 뺀 명제의 반례와 표본 하한](../research/proofs/marked-steps.md)을 포함합니다.
두 빌드 모두 내보낸 선언 1,172개가 원본과 생성자 변환본에서 공리 없이 통과했습니다.
이전 단계는 각각 지정한 정리만 대상으로 했으므로 개수를 직접 비교할 때 주의해야 합니다.

| 빌드 | 모듈별 재검사 | 공리 의존성 검사 |
|---|---:|---|
| 기본 소스 전체 | 23개 모듈 | 공개 정리 271개와 그 의존 관계 |
| 분리한 소스 | 21개 모듈 | 같은 의존 관계 및 이 빌드의 프로젝트 선언 전체 824개 |

두 빌드 각각 빈 환경에서 임포트도 재검사했습니다.
[비교 기록](../research/records/2026-12-30-marked-steps.md)에 지역 이름의 차이를 적었습니다.

## 3차 검증

[검사 대상 52개](phase3.json) · [실제 결과](phase3-report.json) ·
[검증한 소스 버전](https://github.com/nogongpal-pixel/p-np/tree/065c752e341b9d2fc4f1d90c323c3cc0a6145003)

2차 대상에 23개 정리를 더했습니다. 공유 회로와 검사의 동치, 고정한
튜링 기계의 회로 모사, 다항시간 검증기와 증인 연결까지 포함합니다.
원본과 생성자 변환본에서 각각 선언 970개가 통과했고 공리 선언은 0개였습니다.
빈 환경에서 임포트를 다시 검사했고 모듈 20개를 Lean4Lean으로 확인했습니다.
[최종 함의](../PNP/PureVerifier.lean)는
`PathWitness → ¬PeqNP`입니다. [가정과 모형](../research/proofs/machine-criterion.md)에서
정의한 단조 NP 언어의 존재가 남은 과제입니다.

## 2차 검증

[검사 대상 29개](phase2.json) · [실제 결과](phase2-report.json) ·
[검증한 소스 버전](https://github.com/nogongpal-pixel/p-np/tree/123bb522fca935e29ae9a40442e67bd198554cfe)

1차의 12개 정리에 회로 공유, 개수 세기, 무게 층과 구간, 다항식
크기 하한에 관한 정리 17개를 더했습니다. 두 검증본에서 각각 선언 764개,
공리 0개를 확인했습니다. [핵심 정리](../PNP/PureFamily.lean)의 가정인
`Long F`는 모든 다항식 검사 규모와 임의로 큰 입력 길이를 요구합니다.
[수식과 증명 개요](../research/proofs/constructive-bands.md)에 각 비용이 있습니다.

## 1차 검증

[검사 대상 12개](phase1.json) · [실제 결과](phase1-report.json) ·
[검증한 소스 버전](https://github.com/nogongpal-pixel/p-np/tree/be0d28a0bf3633c89bda1d2a37d3050d2e1d6c48)

| 파일 | 확인한 내용 | 남아 있는 조건 |
|---|---|---|
| [PureCircuit](../PNP/PureCircuit.lean) | NOT 게이트 입력의 순위, 출력의 홀짝, 단조성, 각 기준별 게이트 수 | 공유를 허용하는 `Program`과 `Test`의 명시적 의미 |
| [PurePath](../PNP/PurePath.lean) | 오차 누적과 $k<2^q$ | 정수 중복도를 갖는 유한 표본과 방향별 비교 |
| [PureBands](../PNP/PureBands.lean) | 어려운 구간 추출과 길이 총합 | 상단 절단 검사가 주어진 예산에 들어가는 정수 통계량 |
| [PureSparse](../PNP/PureSparse.lean) | 희소 입력에서 단조 시뮬레이션이 정확함 | 유한 입력 목록, 색 구분, 양·음 신호의 정확성, 색칠 덮개 |

같은 주장 일부를 명제 논리로 표현한 초기 파일도 보존합니다.
`Pure` 정리의 증명에 필요한 부분만 추출하면 초기 파일의 자료형을
가져오더라도 공리 의존성이 남지 않습니다. 초기 파일 전체에 대한
`#print axioms` 결과에는 `propext`, `Classical.choice`, `Quot.sound`가
나올 수 있습니다. **저장소의 모든 정리가 무공리라는 주장은 하지 않습니다.**

## 명령

Lean 4.36.0, Git 및 Python 3.11 이상에서 저장소 루트에서 실행합니다.
`lean-toolchain`과 같은 버전이 설치되어 있어야 합니다. 첫 명령은
두 빌드에서 수집한 공개 정리의 증명 항을 확인합니다. 두 번째 명령은 **추가로**
양쪽의 임포트 중 Lean이 재생하는 안전한 선언을 빈 환경에서 다시 확인합니다.

```sh
python -B tools/kernel_check.py --complete
python -B tools/kernel_check.py --complete --fresh
```

특정 목록만 빠르게 확인하려면 `--complete` 대신
`--targets verification/phase3.json`과 같이 지정합니다. 두 옵션을 함께 쓰면
명시한 목록과 분리 빌드에서 수집한 전체 목록이 일치해야 합니다.
출력 파일의 위치는 실행 시 출력되는 `.work/kernel-…`입니다.

### 격리 프로젝트의 안전한 선언 전체 검사

[확장 검사](../tools/export_all.py)는 완전 검사 직후 다음과 같이 실행합니다.
`kernel-…`는 해당 실행의 출력 폴더명입니다.

```sh
python -B tools/export_all.py .work/kernel-…
```

[명단 추출](../tools/ExportProject.lean)은 격리 프로젝트의 비공개 선언까지
모두 열거합니다. `partial`인 `_unsafe_rec`와 `unsafe`인 `ctorIdx._impl`은
안전한 부모의 이름, 타입, 우주 변수와 소속 모듈을 대조해 실행용으로 기록합니다.
이들은 증명 그래프에 들어가면 안 됩니다. 나머지는 모든 선언을 내보내고
원본과 생성자 형식에서 각각 재검사합니다. 명단과 비교할 때 숫자 이름 조각과
문자열을 구분합니다. 격리 공개 그래프 전체가 대응하는 확장 그래프의 시작 부분과
바이트 단위로 일치해야 합니다. 결과는 `.work/all-…/project`에 남습니다.

### 증명 파일만 옮겨서 확인하기

[묶음 도구](../tools/proof_pack.py)는 `--complete`로 검증을 마친 디렉터리에서
프로젝트의 `.work` 아래에 ZIP 하나를 만듭니다. 다음 예시의 `kernel-…`를
실제 출력 폴더명으로 바꿔 사용합니다.

```sh
python -B tools/proof_pack.py build .work/kernel-…
python -B tools/proof_pack.py build .work/kernel-… --project .work/all-…/project
```

첫 명령은 공개 정리의 네 그래프를, 두 번째 명령은 확장 검사를 포함한
여섯 그래프를 묶습니다. 둘 중 필요한 명령 하나를 선택합니다.

해시를 대조한 뒤 새 폴더에 압축을 풀고 그 폴더에서 실행합니다. 스킬이나
원본 Git 저장소가 필요하지 않습니다. Python 3.11 이상과 지정한 버전의
Lean 도구, `nanoda_bin`이 설치된 환경을 사용합니다. 두 번째 명령에서는
`Init` 분리 소스를 재컴파일해 선언과 증명 항을 대조하고 임포트도 다시 검사합니다.

```sh
python -B tools/proof_pack.py check
python -B tools/proof_pack.py check --compile --fresh
```

직접 재검사하려면 압축을 푼 곳에서 다음과 같이 실행할 수 있습니다.

```sh
leanchecker --from-export graphs/isolated/constructors.jsonl
leanchecker-paranoid --from-export graphs/isolated/constructors.jsonl
nanoda_bin graphs/isolated/constructors.nanoda.json
```

### 분리 빌드와 일반 빌드의 대조

[소스 추출 코드](../tools/pure_sources.py)는 모든 `PNP/Pure*.lean` 파일을 그대로 복사합니다.
초기 파일에서는 공유 회로 자료형과 크기, 부정 게이트 수, 희소성 정의 및
`Sparse.soundOn`, `Sparse.monotone`만 가져옵니다. 분리 빌드는
`Std` 없이 `Init`을 가져옵니다. 보통 자료형이 자동으로 만드는 일부 `injEq`
보조정리가 `propext`를 사용하므로 이 빌드에서만 `-DgenInjectivity=false`를 적용합니다.
[별도의 Lean 검사 코드](../tools/PureAudit.lean)는 프로젝트 모듈에서 새로 생성된
모든 선언에 대해 공리 의존성을 조회합니다. 이 감사 코드는 증명 파일에 임포트되지 않습니다.

두 빌드에서 같은 정리를 원본 그대로 내보내고 각각 따로 검증합니다.
내보낸 레코드를 대조할 때 지역 바인더 이름의 자동 번호 차이만 허용합니다.
한쪽 파일에서 달라진 이름을 전역 선언, 우주 매개변수, 사영의 자료형이나
재귀 규칙이 사용하면 실패합니다. 변수 참조 번호는 그대로 일치해야 합니다.

### 각 빌드의 검사

[검사 스크립트](../tools/kernel_check.py)는 `.work/kernel-…` 아래 빈
폴더에 `lean -t 0`으로 의존 순서대로 컴파일합니다. 현재 프로젝트의
기존 `.olean`을 재사용하지 않습니다. 9차부터는 [내보내기 도구](../tools/ExportRoots.lean)가
정리 이름을 파일로 읽어 Lean의 `LeanExport.dumpEnv`에 전달합니다.
8차의 정리 914개 전체와 순서를 바꾼 4개 표본을 두 빌드에서 각각 내보내
기존 `leanexport` 출력과 바이트 단위로 일치하는지 확인했습니다. 내보낸 원본에는
지정한 정리의 본문이 전부 있어야 합니다. 공리, 불투명 선언, 안전하지 않은
선언, 미지원 레코드, 누락된 대상은 거부합니다. 검사 결과는 매번 새 폴더에
남으며 이전 결과를 덮어쓰지 않습니다.

1. `direct.jsonl`은 원본입니다. `leanchecker --from-export`와
   `leanchecker-paranoid --from-export`에 각각 넣고, Nanoda에서
   허용 공리 목록을 비워 검사합니다. 문자열 확장은 끕니다.
2. `constructors.jsonl`은 [별도 변환](../tools/unary_export.py)으로
   자연수 리터럴을 `Nat.zero`와 `Nat.succ` 생성자로 바꾸고 동일한 부분식의
   번호를 합친 파일입니다. 같은 세 검사기를 다시 실행합니다.
   Nanoda의 자연수·문자열 확장을 모두 끕니다. 원본 검사를 대체하지 않습니다.
3. `report.json`은 소스와 두 내보내기 파일의 SHA-256 및 각 검사 결과를
   기록합니다. 버전과 운영체제에 따라 내보내기 파일의 바이트가 달라질 수 있습니다.
   특정 체크포인트를 재현할 때는 해당 소스 버전을 사용합니다.

1차에서는 각각 선언 531개가 통과했고 두 파일 모두 공리 선언은 0개였습니다.
기본 검사기와 강화 검사기는 같은 Lean 코드 계열입니다.
[Nanoda](https://github.com/ammkrn/nanoda_lib)는 별도 구현입니다.
검증에 사용한 버전은 0.4.17입니다. 각 검사는 운영체제, 실행 파일 및
입출력 형식이 의도대로 작동한다고 전제합니다.

## Lean4Lean을 통한 추가 확인

Windows에 동봉된 `lean4lean`은 이 환경에서 객체 파일 헤더를 읽지 못했습니다.
프로젝트와 같은 Lean 4.36.0을 쓰는 [Lean4Lean 소스](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436)로
별도 빌드했습니다. Batteries 의존성은 해당 저장소 잠금 파일의
`b4b25a3886a16daacaf6615c2eea7170a6e8f458`입니다.
이 도구만 처음 빌드할 때는 별도 소스와 네트워크가 필요합니다.

```sh
git clone https://github.com/digama0/lean4lean.git .work/lean4lean-4.36
git -C .work/lean4lean-4.36 checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
lake -d .work/lean4lean-4.36 build lean4lean
python -B tools/kernel_check.py --complete --fresh --lean4lean .work/lean4lean-4.36/.lake/build/bin/lean4lean.exe
```

Unix에서는 마지막 실행 파일의 `.exe` 확장자를 생략합니다.
동시 실행의 비정상 종료를 피해 모듈을 하나씩 검사합니다.
`lean4lean`의 모듈별 검사는 그 모듈에 새로 들어온 선언을 검사합니다.
임포트의 안전한 선언 재검사는 Lean의 `--fresh`가 맡습니다.
공리 0개라는 결론은 별도 그래프 검사와 그 의존 관계에서 확인합니다.
각 결과는 수학적 진술과 구현이 의도한 바를 반영하는지에 대한 검토와 함께 읽어야 합니다.
