module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1951

private def images : List Nat := [
  0xa4d4c259c8100d0732a6810179204a92a0241015b38cc20192a09477de08201cca09478de48010ca15a8d8224fab92c980878d942008867524965a0b83ae69100da204a5518022053b38d0121ea90091bd18633970a804dbc90463aa6810179204a54a0241015b38ccbbc92556060090d02a0241013a38cc63936980878d14201a024308fbc95401282538cdbc91001a846204fbc9500128a6184fbc9100126e608cbada081018824a877aad00392c980878d14200a4e31189ac2ca02a424100dac0ce409ea90091bd18671a6cb0811a28882022ca08cb9d9c822a2ca0813b38c840ab0b100b9b8cc202ea9184dac10eabd4022057930d0646eaa00877c902546824100dbc8ce7d153b1e2023123a3d4022053b30d095d4241015838cc61a92b80898bd42a2a6eb11834c0c0732c6810159204a8554022057930ce53292b00877c102942eaa09077b080a32ea900877c102922eca09478b88095d4022051a30ce8bd55b1e6023123a3d53b1e2023123a494022051b30ce9414022057a30ceb414022055930ce8494022057a30ceac14022057930ceb15d1a2e60331230414022055930ce53c8205e5461910a8a04021567199253e4022057a30d0230165468e30912010ca1518e8225753e4241017a40cc93d4022057a30d0730c404ed040954838c40559240956142aeb00cb4cd8454a80220578b0ce55242410176c0ce100965490673291ab980240d3b2848b38c404d9040954740c4055924095662634b80877c9427266cb00878d14201242540d4bbd0d7d2424100bbc0cc8a98022055bb8d27d242410175c0cc62636980877d1427266ca80878d94275e468100da204a12240359955c08e1020c255524bae785e869100d7a04a83980248d5b28489b054546e0321e575646810176a04a00a44538d0bd189b38d582e60121a501242538d4bc10d20156a4582449e7758c404d90409545458022055b38d25458022055bb8d253e4241015b40cca3d40220569b0d054682410176c8ce6444404eca419d564c44055ca41a1783a86910176a04a5424022057a30ce5498022054b38d06444405e8a419d375580240d3b2848a8136991cb19e2c70a74b80cb4c58480aaeb00cb4cd84b3980240d3a2848202caa184c7c91092a80220578b0cea2a42410176c0ce1214025a12a30ce012424598aa40ce638c404ed040954658c40468e4095233a00159959208a019c4620509d95400a84538c8959911290405e5071994030c40468e4095263ac0240d3a284874180248d5b28481214605612611d6011c23514cb411210112a38c455a0d03980240d3a2848009c46510685953038c404d9040954,
  0x75aa68100d9204a929f4b80834c586aadd3b0d20232277aa34b80834cd8682dd5b0d20232678aa6cb00834d5c67d22ab00834cd86b3846046925118901a6eb09056d60a10166752492b6160126cb19c35d60833a6cb0811a28880126eb08cb6d60801a6eb11834c68a122b0b100b9b8cc03aa68100d9204a012eaa184f6c910549f4b80834c58600a28a308f3cd56029f2a80834c58602a2ca00834cdc6509f2b80898d18675980240d3a2848]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 6, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x1327b7144a09134afc12924c113bfa1099750f19150ed0400dc5e30c8df804a7a104bc070139a10b4d940a97890975bb088363074a62074a6e065a8205f6ee05bbec04caeb03117d0203ac011146008404)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x161693151d86151d8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x1e64dd184a781d72571cda91184a7b1b92481abbea196368184a7a176ecb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x23c01222c0852119581f3ffe209a671f400c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x37476536569f2fcc241e62e51d70ae2cdaa61e62ee2af08c29caa01e64b73566a7275351275352184b92184b91184b8f1e64de184b8e1d72582cdaa529ca9f2fcbbf2fcbc0314a69314a6a305a59305a5a341a6d33c04d3219bb314c432b5aa0305c402fcbbd2e77f92b5a9f2d78442cda9c2af0c42b5a9d2af0c529ca9928f58926454b27534a2645460dc5d7184bc624d3b10dc5d625cac324d3b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x3a4a7e0ec60639c60138d3eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 0, 6, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x3a4a7c3e1d6239c6f83d924b3c3bfb0ec7283b3e9838d5411099980ec72b0c8df904bc030ec727074a6d05bbe7008370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 4, 0, 6, 3, 0, 4, 1] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x24c6f425a75f4598d621196821190641997444cf4543d38d074a60065a8644cf4643d38f033a8442191541999841997540c60524c6003fd3ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 3, 0, 4, 1] 9 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 0, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x461685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 4, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 6, 3, 0, 4, 1] 5 17 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 4, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x5692025692385a12005975c3184a6758f621184a6957ca8c4d9266184a6b569201569237550902548f78548f3752d2a8184a6852d2b6184a6a184a6c53077952d29c4e92b95192674f267c4f267e4f267d5036744f267f4e92b8184a704d92654c92454a92484b92b34c92464b92b24a924749f58f4880d047f5d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x5b9a1a41998f41998e41998d2118ed41995e5f98d75e0aff5b99df5b99de2119612118f94199615e0b075d401c5b99e05c269a5c26a35b99ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x6598df640dfa63925062f5d16118df601250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x81f5c3804a8c7f76217eca697eca677d12667b52a87c45477b52b67ac971794bbf78c09777da5977da5876bc0f75996c72125673ca7f721275748df76aa79d6abc057212ad73ca7072126571f58f7000d06f4a616ec6ae6d46b86c75bb6b3be76acae769115e6803a967114466032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x72124a96ca0476bbfc95924a94bbfc93995d92c00d91c019909a208ff58f8ef5bb73ca618d915e8cc6b88b0df78abbe78946ae6f4a7f88196c6f4a70863c058783a986279d864ae78592758592568592658592ad8491448380d082832d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1951
