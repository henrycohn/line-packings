module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1894

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x1046baa4f4c68c8635010c2baa4f6d608063412080ac2cd5cdc60bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 1 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x791476a0407888)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x300449bacb6d60892511180eba24d8d1448de9100c49bacb4c68c063401046baa4f6d608125012004ac2cd5cdc618df00886aa20d7de4a9250008c4aa20d5cece125100904999cb6d6d098df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 3 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x8c48b2895cece8634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x338405c2a54cecc0de9010c28b2897de4a1251011027aa478de8c98df508807cae76d60875d101048bb2913be4a18df01046baa4f4c68c9251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x310028b2895cece9250138c05c2a56de488dfa100ceba24d2aeb00dfa308049bacb4c68c1250118049bacb6d608863511006aa20d5cece0635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 6 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x1046aa20d7de4a8634010c28b2897de4a063540804999cb6d6d08bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (28, 0x104653988952d18e29010c26214e8da9220eb010c26214e8da921711010469314885a8f864e01102519928d2ce9afb128044328684aefd0b110144430d2ac1d675d201840811c85ce8c032a1200482a4675aad8c09008c08110e6d64a809e50880a190c7de5050b250880a190c7de5050b1010c26214e8da920e29010c26214e8da920b251200482a4675aad8c46010c2a214c7de5006360104653988952d18b25010486494675a911afb0104653988952d19711000805184c7c910002e200486494675a910c47010465328884aef86361208091a0a6d6ce0c461208091a0a6d6ce0c0901102519928d2ce8c470080643a0454aad009e010c25224c7d2d0064e2004862a46752f10bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x3080eb11934c68a1268000828290d3be548090008c49314f4c696861b20142830d54cdd60d500104aa19914cece96870104aa19914cece8ac5000028110d3be4a800100002700cb4c5847889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (27, 0x104eb29933c688402850988900cfada04724301882939175d60c46052014e808d56de48c0282014c708d3ada08998c2014c708d3ada0899980104cbaa913be48198c301c2a11514ceccc60510106a11917de4a12000104cbaa913be4819980104abb2914cdc6998d0104abb2914cdc6999901142830d54cdd61daf3008e809156de4ac5f23004eb11934c68a45f2011829290f3c6969daf100c8811557de4c91ff10088b19d35c68c11ff00086709136d60a85522018a9090fada06198d01844b39935d608c5f52018a9090fada061999019c4a09516de4845f520142830d54cdd60d5d20142830d54cdd61dbc011829290f3c6968d5d201829290f3c6969dbc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 30 w = true :=
  ⟨unpackHints 5 15 76 [
      (18, 0x184c9114fada0805bd30810abacb4cd843c01500829590f3c68ccf4511808baa4f8d184d38d0184ca11517de48091211810ba24d7d1448de530810abacb4cd843c0301142830d54cdd60d3e510149090f6de064be7008c4a31514cece8a8f510149090f6de064b4e100caba24f2b6b0538e510149090f6de064b300100a9090f6d60602350100a9090f6d60603ad100c8bc24d2aeae0df901046a29917de48168501046a29917de480ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (27, 0x18829390d5d61646002014c708d3ada08990e40a50700cbad984191510106a11917de4a120240a50700cbad9841afa100c89114f8de8cc94c01142830d54cdd61d6c300909090d7de8ae9540100a9b9871a6b0845200948800cd9d1c4049c00910700cb9d184013b100caa11914cecee917011829290f3c6969dad008c4a214f6de50135810088a9a0d5cece494900904a19915cece930b0100a8b2871a66e83a7000c29114f4c68c8363000829190d5d60e037055840830893cdd4610403082938cb4d61611470004a891874ce8e849a20142830d54cdd60d5320142830d54cdd61d99011829290f3c6968d5c201829290f3c6969dbb00040728893c5920030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (27, 0x50980920cf2c696e29350988900cfada04724501882a410d5de4e53ea40952800cdad9c4402e2014c708d3ada08996f2014c708d3ada0899750104e9b2c93c68a64ee301c2a11514ceccc60610106a11917de4a123820182919175d60e472b0104c9bac95d606e4ef20186809157de4ac6bd01142830d54cdd61d9e300909090d7de8ad3e1100caa11914cecee403011829290f3c6969db0100c89114f8de8c98e100904a19915cece9239000c49094f6d60805592018a9090fada06198f008c4a29917de4864022018a9090fada06199b019c4a09516de4845f620142830d54cdd60d5820142830d54cdd61da4011829290f3c6968d5e201829290f3c6969dbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackHints 5 15 76 [
      (18, 0x2018a9090fada0627ab2018a9090fada0627ef2300a8da871a66eca6d2018a9090fada064b13201528090dad9c612752018ea9a0bbc902ca7f6100e4da633c68a4a6100906a11917de4a75bb01186809157de4ac6ae03082938cb4d6161144018449b9895d6d0cae715240620913bd56115e019c4a09516de4846b80008a9090f6d606032d0100e4b2633c68a03a9008c4a29917de483be703082938cb4d616114a01a0e600899d1420407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (17, 0x2018a9090fada0627ed010469b1c98de8a1997201528090dad9c61256010487aa478de8c996cbc2af2494c30048f58f0008a8090d9d1c600d001a0e600899d14204062014c708d3ada08996c2018a9090fada061997010468a9897de92125640a50700cbad9841af9018026c1055d64e04060008c708cb9d208813100046891897d64a00d0956ef2414c30048f58a00048791478d64c81310026f2414c30048803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (31, 0x28928090dad9c612650308ea9a0bbc902ca70500828510d3be5697a360086aba0b1a6764dc70184e991898de8a4af2008caa11914cecebbe9610164ba635d606cd787100c4c2a35de46dd6212152800cdad9c44025610164ba635d606cdb7610164ba635d606cd87019c2a11514ceccc72810090ba24d3be8a999d610164ba635d606cdc401182919175d60e472701142830d54cdd60d0812ac0820cd2be54dfe600904a19915cecef5bd000829290f3c68c83360100c4ba635d60683ca308086c2455d6ce598f500828510d3be56982b0184e991898de8a27a9308105baa54cecc0de4118106a2457de8abc02500828510d3be5697721100a7a2476d6d0196d01142830d54cdd60ced12ac0820cd2be54dfe510088aaa0d3bef2f5c6000828290d3be54811c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 6 62 w = true :=
  ⟨unpackHints 5 15 76 [
      (38, 0x1142830d54cdd61ca801142830d54cdd61c853008e8090dada4ac5eb00904a19915cece92092004a899899de8e9255011829290f3c696b2c3011829290f3c696cf2f011829290f3c696b2ad300909090d7de8acb4c10090a99cb4cecc199e610168aa877c9024d93610168aa877c9024dc3011428510d3be568b77011829290f3c69690e32004c999c95d6d0a7ec2004c999c95d6d09996028928090dad9c612ad300449b9895d6d0a79d300449b9895d6d0bc051180e5c2a56de488df760082938cb4d61639a3008c89114f8de8c934b30082a410d5de4e69800114c708d3ada08996300906a11917de4a1307100c4a29917de4869150118a9090fada061989000c49094f6d60803610100c8aa877c90203c7000868090d7d64a836b300449b9895d6d096e20184e991898de8a16f1008c89114f8de8ca07e008c89114f8de8c8da202052791478de8c9af000082830cb4cdd4014201810689057d64a840000044899895ce8e80cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1894
