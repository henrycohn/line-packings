module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2493

private def images : List Nat := [
  0xbb6a01224f2ae06bb6803424b2bd0201195819c255a69510169c594408ce510168d192408ce7de4022a876c102510138d994408ce12acf922802322703ac811a046526b8a85461017920ce30095bc1c8129939285461017820ce34a8a2004e835161224fb2a80341a5142eda2240339658de4022a877b5028da4022a877b50210093b2988341d59a6a023ac35b6068a660232c35d5c6b80934d5c6129915090f8da80349a5a80899d9c6129915090fbd240341a5a80919d9861214f800954ddc61299380089ad9c612993409517d2c601193a28577c90c200d0646c2011533be8899a0babae0121a5b8089ac1c61299390089bc1c61299514ae401a0d5a6ae142a4019d75a66c142a4019cbba66c15ea4019d05a66c1426033acbaa5846468022ac77c902332c2011538be8812a66011968a6ae12aa6011919a6ee1562033acb9a58435a820114c8be4804d2e232b138d7714ea6011cc4aef015a660118a8a6ae98097a398612151342801224dbbd449198810090759541214e30092a45961594e30088a4593aadc695a034b080341d4408179b08a011d2408ca656171290e200d493616740d6610159204a33a0a20056ab5121220c200d492dd671a0b9daa0121a533a0a20055bb512b464022a877b50212290200ca7b657341d640812ab08a359d4408109b08a1524e200c86ae17a466012acf3a58435a0a2004eab5123490c20050bbd5414a0c200c8a2dd76285671014920d03424a2004ebb514600919da861214f70093ad986121519c68022ac77b502b285461012820ceba85461012820ce8a85661014920ce0285461012820ce14e80332c98bd440464022a877b50248095bc1c612993018579b08e821541215681812a308e030968184ea2912710174d60c508d200089ac1c612993146860118a4cece61017acdca408d093e840090d3c6ca920556de0a200ce8be8022ac76c90214a0c200c85ddd5b284f8d10c200d2610159d9ca408d0a10138d98a408ce93ec01228d3c544342440090e6de8a142c4019c85ce8ca284fbc90c200d0a285661012820ce3004dbc24e22914011578184e65112100cfa290c24257008d5611ca44a17610154cdd6508d010091a215233996728568100ca20d28a84fbd10c200d2142e4019d25a6ac34ac01228d7c544051a6122567957015a2033a8b9a58414e8033acb4c584aa8567100c920d0046e4626633be8a14ea0232d14adc6028547100c920d09a8567100ca20d0342801224d7d944008d1a2892439961008fbc91033154030967185492910030947185792910732834cee022a277c6c022a834cd868cea0232c34adc6a5e0022a477b502,
  0x1221251015b38cc010d7a284e8490daadc695e034b0803490c200577c55440a4d7da803416540a4d7d2e0341653410c20055bbd525485461017820ce40a0dbd2403396540a0dbcaa033965010d7a284c74112a36e01224f2ae06201d3b2982342a9530568100ea20d220191a2ac233a69018979205073154230148d95371848010d79285463910238169b155818481014f919102329700895819d24299600893ab8d042996b520022a477b502a5a0022a477b5025305671014920d081a4babae0121a5bc64022a877b502201899bac612a91010579b14e81914010578b15471912a32434c6e0229e7bd20022a477b50265a4022a877c1029b2834c6e0229e77328022ac78c9027aaa78da6023123a2a677de202312303ea454ac33b60815a40332898bd440520022a477b5024cea023ac35b6064c6c0232835cdc65d5c695e034b0800091771a045524d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 5, 0, 7, 6, 4, 1] 4 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x38ee203ad120287ff01a770001f1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 5, 5, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 5, 5, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 0, 5, 0, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 5, 0, 7, 6, 4, 1] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x5071b05071205071105071304070d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 5, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 5, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 0, 5, 0, 7, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x1a5b3b193111194e6c18f1c017403b164d9c15402a1460cf095f1f095e8b13df9b123a6a11a3e00954cf0954ce103e320f1f000e26c90d52ab0c4a810ba7d509533209532f0953300a03f2095331089f4f071270061b32)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x47e48a46a4f5469fd345281b44487b44487c422378439fd942237742237a422379353f2d353f2a353f2e353f2b353f2c4042e43f41e141745f3e43ee39677f4042e33f41e03de48e3e43fb3de48d38ab593c9fbf3bec593a303c39678238ab8c3c9fd23bec5f3a32dd39678138ab3b378c2f3534f236912d3534f11b453c0e27093445383345360ba7dc32458b32458c31035731035630084f2f01ea0e27230e27272edf6f0d52ba2edfcd0d52b90ba7da0ba7d62ede4809533c2edcd509533d2a5d542dcae12cdac12b0ebb2a5d50193d602984560a03f5289eaf089f4b2710e0269e51258f07200760241e44241e42241e432110c2200ace22e146232afa22e12b211076200abc1f9c911f9c951f9c901eae781d1f8f1d245b1cd3fa1b460c),
      (55, 0x5e44545d30d45c33e05b32ba123a6c5a23303246965933bb324698324695582f9d32469732469456b7e857a9bf56b31c551f1554225a11a3d553e6310954e752e7360954e651a826103e33508e924f9f454e1ca94db0cf4db0d04db0cd3967894cb3cd3952d93952e61b45524a3b4d423b4b423b4c423b4f423b4e4a3b4f4a41e849bcc04b739647e4904a3b4e4a41e749bcca3de49047e48f43a534439feb4528164867f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x324fbf61490059244660da7b095f265fe06d095e8e324f7a13df9713df9e325056)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x6ddac2645a723952dd6ccad83952053952043952066cccb56ccc943966f16235c06bdb433966c26abfe269d39468bbd367906560d9ef1460d439678566e08239677439677365df233952d065d9d83952cf645f8136912b3952d13952e163d42863d3f322e1246235c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (74, 0x83d2c03967673952c074453782c5373967693952c274453d703afd703afe703afc4042e181739c3967604042e03de48c3de48b38ab573bec583967623952bd38ab8a3bec5e396761804b7e70232a70232b7023296f23d6164d8d7f76d7164d7a7ef6dd7dcd7a7c0b727a17717b09157a174b7a1749790ba922e14522e128790ba81f9c8c1f9c8b1eae743953f87446073952ae783df23952af3952b077a100764f7776504f75df6f3952ab3952ba74453873b93939675f3952a73952b573b93a72e44e7199e43952b470232d70232c6f23d76f23d8164dbe164db66e725a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 5, 0, 5, 0, 7, 6, 4, 1] 4 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x38eb803acf603acf00287fd03ac8701a7da01a7d501a7d601a7dc8a9fbf8b1f848b179a8aa08576467e893e9476467f88302576467b7646818720c0001f11001f127445338606e77645867645888506ba764585764587840184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 5, 0, 5, 0, 7, 6, 4, 1] 11 2047 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (86, 0x9bc852aae1072cd3296de7b793529d43a509a5e737a445609bce319bce04a1d39f2cd4baa9730593529b9bce30924c4f924c50924c51924c52924c539123289123269123274223d94223db4223da4a3b49423b51423b504a3b4aa8f36aa4455ba79e15a79e16a69bac43a531a5e739a4455ea3972ea3972fa2939442237b42237d42237c9c4a019bce329bcde3a1e8c79bce05a1d3b499dcf82cd9a5a076dc9f5a559e60f19d4a599c46f69bce109ac5da99dcfc98724497c01c96970f8d92ee8d92ed8d92f18d92f08d92ef8d92f98d92f88d92f7951f0f951f0e951f10941f4c941f4e941f4d9367b39367b1924a9a91233390c9898ff23a8ee4a88d93018c1f1a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 5, 0, 7, 6, 4, 1] 10 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 7, 6, 4, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 0, 7, 6, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 5, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 5, 0, 7, 6, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 5, 0, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 5, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 5, 0, 7, 6, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 0, 7, 6, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xab0667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 5, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 6, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 5, 0, 7, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 5, 0, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2493
