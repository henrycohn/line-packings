module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1243

private def images : List Nat := [
  0x120eb48cbab50200a06b4dcbaa584a3d11b2853610067559351011b204643e91b285361006040464594fa4d845088074d89a9e3650102a46c579e6c010c2855cbba66cb4d915100fa204604d915100fa2046a010293ec569e2a50880646c999df4010c274d8baa6360010293e8569e2a64ed15100fa2046bc68f5100d92046b468f5100d920463010295e056aeae011ccb40cbac9024524db40cb710021010685e456be8a95d0fa285161006101c6ade055b64890046442856beca700c2856c55a66c301c4ade035b64810144a5e477b60865a915100f92046b0e6965220229e7b8e6965220229e771802232d3526b098ea965a20229e71280432215736f23380412212536b6130043215783e541200433a1562ef21280434117736543200223a1562ef2140062291663e9299ed1655202396301802231d3526b000eab74d202322701e71655202396300e6965220229e7001849d5c34ae060490fa2851610061200433ad362eb00399351011a2046000c2855c55a66c051915100f9204610206bc9056be8aa18022324f5263671802232915267610144b51077b65073215bc8c55a040a32f19b8c55a0401200433a1362eb6732d3ac0c55a040032919b8c55a0401010495e076aeae031d3ac0c55a040856ed9204f51006a5a4f5100d820460524f5100d8204620193508d7a220e2019471853b410a011d3309578228c010483399584eca0010f92851610069520db204f51006001915100f92046010464298f94696a4a0bb38c9610020104833153746d400888530d3b55d0b3a8c9c0c55a0401200622a5163eb6b426ba38c961002010483398b84ed4942abb38c961002010464494d83e960088c551077de5083accac8c55a0400088a638c9ade1203a8c9c0c55a040001cc9c0c55a0400104642a4d83ef4ac2ed9204f51006b42ad9204f51006042ad9204f51006b524f5100d82046010464514f946cc201d662851a4906201949284fbc1061280623289746f220194b38cb9c102011c69d9834c68a008c883895b4d8a800c2955cbba58450806232d374688801c4b48cbab5020088a638d3b5608100d09214fbd1840119471853b410a100d04514f95984008d073093b51481008c5490fa5e06011d68184dac90a2018eb51478c90244a8fb28516100644aefa2851610067008a65a034d646128043224d83ef40388c508d7a2250120043424b736f4128043490d83e96340041224f536b61200622a9163ef2922efa285161006922adb40cb710020088c740cbade480224fa2851610062018a9d9c34d606942eda204f5100663ad351011a2046b32915100f92046032915100f92046,
  0x3080495e0d42eae5008c1224e342d4509120119033ad445a4fa28516100601a16128924518e5008e1229034acc03a1622853651064524fb28516100671a150118812ad3008d022992452ce100d05590e232929510db40cb7100295a0da204f51006659d351011a204674eccac0c55a0405008c1224e342d5909100114e332d4008ce2299044a96855ccbc8c55a040009100114e33292852ed9204f51006652d15100f92046a4aef5100d8204695aaf5100d820462014c8de833be48a59915100f92046202cc8d1433be4848eb375d60341a5b31d3ac0c55a040bd24f5100d820462028a7de433b6080128a8d9834cdc60118a9d9c34d6067599351011a2046a5d915100f92046652d19b8c55a040a5e4f5100d82046659d3ac0c55a04058ea985da0349e5501848de833be48701844cec71aeb0a01447de433b6089520bb38c961002001447d6433b60888e9764d203396550880646d349df41aeb774d20232275088074d9549e361a6d365220229e71a67565a20229e71ad3575a6023227646d3ab8c55a04064dd5bc0c55a04001250bd0cb6bd0258ef5849a0321e558db7951e03222503204b48cbabd0289ed3551e0121a560880855cb49e760408e659479d102010c295e0d5a6ae03d11a285361006010c2855cd5a67633802232925263634002231d4526762028a8d9834cdc6b399351011a20461208053ed389db4120806455599df648ed365220229e748e7565a20229e701102a46cd79e6a9b2d15100fa2046ab99351011b20469d9915100fa20461208053e9389db79b1d5bc0c55a04001102a454d79e760110293e8b69e368da8f5100d9204634802231d6526b043e8db48cb81002]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 4, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 2, 0, 4, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 4, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 3, 2, 0, 4, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 2, 0, 4, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 4, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 2, 0, 4, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 4, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 4, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x38fe1038fde038fdf038fe0038fdd01093b020d0200007b11dbf010daeb18dabb17c94516d4f010d9c5150f7d144fc4058411058408038fe8038fe9038fe7020d0000008111dbee11dbef11dbf111dbf210daea10daec11db1f11db2011db2111db2210d98c13d98611db7811db7911db7a11db7b10d9c410d9c611da1011da11124cac11da12124cc411ddfa0fd5d50d581c0fd5ce11dd200fd5d110df1d10df1e10df9a0fd0b90ed2e308d39208d37708d3910a70f50770910a6dd00771590d50f00771bb0c907d0cb1370bdc000bc3de0a6b1208d3a109285f08d3a207715806eed005840105840304cd2b038fe6038fe3038fee038feb038fe4038fec038fe5038fe2038fed038fea01094b01094e020d03020d050108f300007c00007e),
      (41, 0x90fdc092e6d23cdb80109212253f82146070cae742052d308d4cd08d4041fc63f1e4a0e01092801092711dbec11dbed10dae911db1d11db1e10d98b11db7611db7710d9c311da0f1d54de1c56161c56141c561a1b5beb1b43bd08d2d508d2d40770f41ade6c0770f30d50ef0c8fe10bdbec0bc3be19cfc30583fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x3e4b4c3dc9493ccb4e3b4db73a803039915e380001378eb033a4592e893c3516552f3c402f3c412f3c292f3c422f3c2a2f3c3d2f3c3e2f3c272f3c3f2f3c282f3c3a2f3c3b2f3c252f3c3c2f3c262f3c382f3c392f3c2436409733a45733a4562cb5052cb507350a782cb504348d2f2a81f72a81f52a81f62a81f433bba7313ba133bba6313ba02cbf5f2cbf5b2cbf582cbf602cbf5c2cbf590ca7ce313ba32f3be43227152f3be2313ba22a832a300ed0302d022cbf5e2cbf5a2cbf572f3be32e94a72d19f12cbf5d2bb7832a832b2a8329298021288727278dbe278dbf268db9278dc0268dba278dbc278dbd268db8268db7038e2b278dc1278dc2268dbb038e2a25809e2405c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5ec54f08d3755d62f55ce75b576f4b0d50ee5b8b2d5acbfc5aaa7559e927582a12576f4a5682e55584e454052c518449538293528144518469038ff3038ff0038ff1038ff2038fef5087a9020d0a020d06020d09020d0c020d04020cf7020cf5020cf800007d4f009a4f009b4e016a4d007845a48645a49045a48d45a48745a4924aa11a45a48545a48f45a48c45a48345a48445a48e4caa5648b52f48b53045a48945a48b45a48845bbb345bbb545bbb74aa11b4b9e6945bbb245bbb445bbb64aa115492a9048bf794791ea4791e94598a545989e4598a64598a04687a84598a445989d4598a245989c4598a34480c842812c42812d430a884281ff418dc5418dc6418dc7418dc3418dc4418dc9418dcb418dca418dc84005c44005bb3f0047),
      (65, 0x11d55b11d55c4ababe11d4a411d50f11d5104aa1174ccbf56d63e16cd06e6b71d26ac68d69d89e6889e363091f6309206309296308d46308d96308da6630bf6630bb630914679f4f11d3e5663ceb11d3e64aa11965e8d765e3b964469e6308df6308d66308e011dbf311dbf460beb911db2311db2460b4415acb5711db7c60beb611d92a11da1311da1458304511ddfb0d581b11dd2162acb661aca15aa91711df915fb95e11dfe411df9260beb860c21011df085fb6ea11df3e5fb96111dfad11df3f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x8baf0b049c6d0108f58f0cec4791ef4791ee4598aa721784278dcc8e0d618d3a8a8d11808d11618cad328bb9a68a918a890b99880d76880d7a838d75870b75860c698598cd84911a838d1282064b73514581b51d7be0d673513380750b80750c8075278075287fde6e7960727de2197de21a7960627de1bc7e52857de26b7de28a700baa700b91700b93700b957c0d747c0d787be10078e67978e6857add4a700b8f749c8c749c8b700ba873517f73375879705379609c78c19679608c78c14b700b97700b9b770d78760b7371816b75009345a46e45a46f45a46c45a46d48b51c48b51948b51d48b51a48b51b45a46b749cb6749cb5749cbb7337a045bbab73376d48bf6e48bf6f48bf6d720b9148c33c718159700e2c6e064f6f06436e0649),
      (6, 0x929e7191a138773e8791a1379094378ba8d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (84, 0xa44f7da3d3eea25e919fd8cda18f0aa0914d9fdef4700b9a7c0d777c0d7b7de13f760b769e91fd9d98ce9d98cf9da4b06e064c9d98d081b5287be0d87be0e99b549698f1709b54a098f16f9ce25e98f16e9b549b7de21d7de21b9b548c7de1bf9a613f9a6140700b92700b94700b967c0d757c0d797be10199f0b398f39f7add47700b907be1457be128700ba97be1177be11b80751f8075329774a37de21c965ca8700b98700b9c95117c760b7494846f75009445a47645a47445a47548b52248b51f48b52348b52048b52145a47045a47245a47345a47145bbad45bbae45bbac48bf7148bf7248bf7093106f48c33d4281fd700e2d6f06446e064a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb808ad4791f24598b3b598b491a150b72d73b6324bb5a497b405b6b31771870b728598d1b315e411d3e7a3d3e76b720869d8a1b288deb18ceb69deea6308deb00ce9b00ceb69d489af08acae91f4ae91f3ac98b5ac98b6aca498418ddcad05b7ac98b711d4a611d512ab5ac9ab5b01ab59aeab59e669d8a469d89f69d6456308d56308dbaa3d9aaa3d53aa3da7aa3d236308d1a8174ba8174963091511d3e8a9c74b6b723b6b720aa9c75969d8a0a9c74f6308e16308d7a6011a4d007745a49645a49445a49548b53148b53248b53345a493a814dfa814d6a814de45bbbb45bbb945bbba45bbb848bf7b48bf7c48bf7a4791f14598ad4598b24598af4598ac4598b04598ab4598b142812ea73cd3a600f2418dd9418dda418ddb4005bca50ab9),
      (11, 0xb610e2b70f61b610d5b9103bb309a5b30b76b910b66308d3b30b75b00ceab931bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0xd0c985c114adbc092abc08e2d13518d0c95acad55dc9cd80c114abbc08b4bc0922bc091ebc08d8c114aac114a8bc08e8bc08f4cedaf2cf3d2acadb84ced9cdcadb85c9cd86cadd3fcdd4d1cadf93cadfe5ccd9e5cadf94cb5f9ccadfe6c9cd7ec9cd78c88ceec75f93c67214be011bc59044b808ddc40ceec40cedc40d01c40d0bc40d084d007ac3a468c114acc3a466c3a467c3a463c3a465c3a464c3a462c2a715c114a9c114a7c088b4bfb518bfb517be00dabd8deabc0de3bb05beba05b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1243
