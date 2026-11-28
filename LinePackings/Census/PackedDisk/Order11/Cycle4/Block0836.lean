module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0836

private def images : List Nat := [
  0xac04871812511936008e30a8a440046384aa24f389a8c908044bd50151d1200cb4b24283aa0330a99a853a44066152f509d4980cc2a62a155d3019854c551651477c80241404530c244e3478a08918046bd54700c29d20a434b2100d45120e6268600a6c2410a781d0a88d24ada54ba701aea0334ae3005561248544068488eaa1ab1c2a6720409b08a92804408d163aa25009041a8c74e29a386b980cd28182328889ba15121543008f8b260611461222f95406009cc2490a8813170d73019a5040ce40813611405008811a2c74e2c9b869a80cb28a50a90066adc964e91011433bd0e01855849486958e9c069a80cb280c014d848214f10104ac24c53ce02091461a5072c022228c5424f3b1d480d33019650464f011433b500649c34c4065940c8b869980cb289128008a3be8c12152011878d1c024942440efab552120803360ea0a089008a3be8c33994100898aa48909503028c23804730468267558948900d02b6ae12212019c55d58272206011b2550d375402415b0519d0a80482b64a13a93019855c52e6009030a8a44a12121c605144648460560e51189141d5019855cd2244240338adaacd044802515f4638c01518492151a3004718525220033a046551258d943388012e08931c6810025c914940ce408156114014904551b079c4a44080336ae9890034944a3991a41c65cd820112643a020117564c50520c023e4ca090a918047d1910308a3090f942a0341c0120ad9280c011c614948800c88004a2be4c030ce2004b822408090e3024a2300a120803360e989c034104a3152148807a1503328281012429c66500411a0a4518e9890403e4a81994011027aa4c342b3100d04128c53e0201a482518a78040341049314f78880a21503326021851532487562ca3869980cb2804403d0a81993200488b0d253aa05184c23a48854ce00a74641045090603650511d5530487101491a091b270ab8ea2000430a747291069a0c708044cd54338029d5904114021851a314874c48201f4540cc9aa4024102a30ce8484861014719602204f9298685469855937156602a4243080ac0ce9a691011833bd4064e8233931594127d48a8a1a71c94024102a30ce341d4508126112e6009581a6a121c9a4c0460cf152a4243880a40cd9a6b1011833bd40209557199244040511f24199489a2ca08044bd52901447d62662462aaa46011af4c5f212184052065bd4024902a30d0,
  0x52440067157560a4a898047a594981848d5e851c7303091a3d0a38c557448032d2c91a6ca08044bd50a98029b090429e022986122b38bd521208033db0a0244518487b61404255119a9595ee99a040096d451d03488012da8a519170d3301965001848c9e851c6242a80230f19b8554400451df264cf17b28a2a0403558e100898aa4091146121b075052550c0235e98c4734b28e2acc014a15019c55a59230814429c4645933388012e08a44f27b28a2a04004048200cb7324253260238e9ac2501208032dcca490682840ab88c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 2, 0, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x2622a0131130098d7804c46c0263e00131e80098f4804c7900263d608258d03148e018a46c0a4092051f8300996c0089ad80262bc0131e7009968004c4500262b80131e30098d8004c58c0263dc0132d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 2, 0, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 5, 3, 0, 4, 5, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x9892004c6f4463790146181102f37864ade432599c1e817c08348b864a888026410013205009905864b3d43a3f821b223d0d906b05186083256f41656e80a312684a2c0c20d27610690a0824a583a05dc18b4e00a344e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 5, 3, 0, 4, 5, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x68a0ea292a5c1d8d580e52fcc729b6e36772b14964f0d141c05254e0323fb60834810a4a80c606512292a5f178d980b0a1205460e0292b5514965d8a4aa684c4b02252ee5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 3, 0, 4, 5, 2, 1] 7 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x789684292c99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 5, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 3, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 5, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 3, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 4, 5, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 3, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 0, 4, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 5, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 5, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 5, 3, 0, 4, 5, 2, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 5, 3, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 5, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 5, 5, 3, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 5, 3, 0, 4, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 5, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 5, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 3, 0, 4, 5, 2, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 0, 4, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 5, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 5, 3, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 5, 3, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 0, 4, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 6, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x3e0cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 6, 5, 3, 0, 4, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x14c2a18a02b604f154f278ad41302b18941752480039230b3b1102f80843f3a4000eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 6, 5, 3, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0xb01624580b112c058a9602cdcb016785614ae2b0a56950481cac2958541204)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 3, 0, 0, 6, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5f20a62f905257c829abe41456020a1af904ed7c8270be413c5f20992310e8974a098bc4e605d2826ae9412d7205be6202b055019cad842315406a0b40f06211188acc549484461eb025292111882b806c15803e4aa01fc5500feaa807ed5219bca419c4538e119ecad24f6568e7933c3539eca9ece859487014a21b075089278c0cef53c56829e2b43489d0922cffc93b0f489b3c1b4c43bc2621e892c7dde7b2b443d95a11e4cef8f6742a950b55489353a4c954d224d56912612470fb2238806d0265888620fb461980a2d0fc50705ae89462b43105021883f109037e84818f41c164a04cb04fc54d27c553d3d95a01e4ceecf267787644633a9c0e9d46760e4b332705a6d37c74a9603c58d907ba6b5f9834ad389983c54ca04c26202b530840297c0b5cba077c5a015e),
      (96, 0x5f188e374d061186548c23635611b1a308d81dba895cdd3419461952a310d9dbd0bb6de85d76e9a0bbf0aa35f4f8b47641f06c1ce61e4cf01f04ff8bc45a23c99dcaf8c4c97c624ec23638731e4f2f11721788b8ef60ccd78081cbd05859e82c32ee116879057cbc82499e0189cee0c6276bee5b3d8e0d9ec832dd44f345a012bb5f729188748ed7dcc76bee6ba9e2d1b07caad83e533b2333360e715d22108de7f5473251eb79fd4dba89e8e439c7719641374d1091865928c32ca4621d1b79fd41789cbcbc537170bf43b79fce1bcfe7cde7f4f6e9a209f8a8f1b4fd30d83e733b233b1d919dcec83f2d739cf6aaccc1c169b1a4fb0ad10f0867b366b3054999606486202b16403cf31810bd8a077642352c211a98108d4c4846a5442352b211a97b08d6f9846b7ec235c0),
      (21, 0x8131d27e1552415c9d4ec88b6ff3a0a810590a44ac410263ac8c32b14621bca597d0d2ccb268131d17e1551c021d39f8555076445a3b2056bfce825fe7416be312d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 3, 0, 0, 6, 5, 3, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4620d4c21f74ddafbc12c7d3d92a5594952ac6469c6d2a5298889ac9c44d64a226b2911359574882f4a03aa9ba6f071320424620bcc44db7a4ef616ed7e1c92a513444db7e46a65ad739bd211a9d908d4e4846a7442353f611ae8b08d749846ba6d10ef2211a9c308d739846b9a62029a901aa6aa80d523e04951d1ca38596bfc2cb5f4f264c67942f6511d181f8e6adae35ff0b2d82511d132844946361f003033a24f1590278ac89026da68c4c3a843ed223106c210fb47187e524b1f8cc2cb5c2165adc79325d511d16458ae96226b211135918596baa542c7e2814c29e3557898fc023105f2226d950e417a86431dbf0a7921653d30b29ea3ca0cbbf0e8094435d2d55992382d04421f638b01e11087d8f35afcb9a563092a1e1862029c2f81521880eed8a02b506003a),
      (46, 0xf264be9328079d2cb59e4c9657c626abe312a611b2ace564d230fc95234e379a93304dc979a6a4bd93525eb9b92eecdc977a6a4bc33725df9a92f1cd4978a6419a2f416177708b53b8459de415f9302561889b66c39842df853c50b29eb3ca0cc444db325e4d16c23650611b27cbc9a32226daade85b3889b6bc44db5a10fba8cf5cd167ae70374ddd5189861087dd5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 3, 0, 0, 6, 5, 3, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0836
