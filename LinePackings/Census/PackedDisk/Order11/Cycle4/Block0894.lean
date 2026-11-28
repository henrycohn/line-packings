module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0894

private def images : List Nat := [
  0x4a2f510081198084902010cc53c0f920402198a8be5440804331517d6481008662a32abd02010cc54448011949be2b342b2408043314f0104684eab6bd127d102010cc54404119d1aae6d446747a880408cc00806646497a880045ea2010233080121d58b66b3100e30910536b3010488566d5b8c0208ce9d56d82080122159b56e30090408ce62e75121440198e8d242410067517193004408cc9c57570904019948be4a120803328e8c9402204674d8bac20f55248134c024680229f23b50293d51a204d3008f909148a8ec2029193d44030c2430c2011548be48a3e125100c3090241804549f1a30409208a7c4eda89060115283e8c3304022a917c90c3100244a0fa284e01993a262a20086122156ae6e00944449ed3c680218487560b9b04e61804522548c1f2a288061848abe125100c3090f8ca8a201861200600910935ea2090022a547c58600888955ed3c5407c24a20186120516180452254790137184862a1588a8c3008e42a428d186011c8548049c1023518e5891251006a3991a38698c980228e242880332748bc0472046652335890a200cc8d24f6190201153a45f17808ca4c6959a2a0119498d2e345e022a931a586718801220dac94c8ca8a201c6120ce820402518a909ca200ccacd31340801224dabd40255c6122506ac55200ce9ad3160a86011537c52c60aae200d282d2299006651317aa829b080341cb4a85561006941c9a0a6a200d073120255c61224d82c027d1444424d3809561848941cb1218601155849f162e74718801204e200cca2e714d5e022a511a58693c04652234acc66204022a748bdf26d608110065be20232931a56680a6e300945312271006651338a84a3008cac6697004f51112855a713944019934c68681002449afa284a7180464533a822454aaf19da833102011538be8668048951f1510d11008aa3db24090c3008aabe33338801220dac95154e8c2010233851200cca25f25022233a932ada8120c022a4fac590349020128c53c48618045564f899881008a8d1f29b8698d180228ec32880122b27c40f0119288d2b319881008a8be926194400915849f27808aa446961a2c95144038c245451718049298912186011557ca2a8808ca4c69719f10115498d2c301e022a511a5868ad92a38c8100915b293719020104e200cca263250222332932adc8120c022a0fac980230c243a149ae2f5ce8c31002409d46180482152,
  0x8a7c0ed40848200cea2e7160904019949c5ea1200674e8b8b0934d62c20142338ce1008a946ad431c022a743c50265004546477a04a1100674ea98b0483008cac66b70086121d3aae2c93e914900c309557ca2920186129f1a4d24030c2501f28a4806184a008c0232714adc03004a945af49002019d38ad2c209c601153a452c049020114c89df34d22c201423399301151a1de814533a3080508ce8a6935900e30980711954cc678a80430912abdab801338b080508ce0110233ab35b6006008a8c8ef40804309109d5ab719c0122126d1447188012a748a58011152ac5e74b0061008a945ed441f492880408cc93e3451008119958c9ea20102331f1a49440204663e33a2880408ccabe5051008119917d24a20102331f58c94402046601f192880408cc9c5f56a0440196fa4a0a20102331f59414402046601f282880408cc202061224a7b6a4038c2441526d5c261804522919cc4c3008a451f1]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x43654021b24010d7c0087a50043c84021b56010f88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x202f440d9e4c07caba83e55dc202bcf0d9e4b87cab843a1baa1d0dd40e86e185471a02a38c8151c560d9e4a06cf24c3272da19396c0c9cb7864e5b826275a090b110c9a6484401fc2e1d741518930a8c5405462382a310213136a08803603c8d041a46980d234b0507a48242c000e18f2040a55010faa8087d48043ea6021f54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (60, 0x1017a105586ac4a62bc25316f1015e7055096c4a62a61d0ddf0e86ef05471a88c1bae1561c10aa13c114b0b48673882c3526161a928b0d49c586a502c34952006a28b0d4807c66521542330aa11705508904a62ae2c351f0e86ed87437702a3872151c460485890f52d78220100090b151d1476844020c72207c27183b138c1d07435682200da2301061b94138d0d60c4a62c60a0f4a1905410242c0462194c2f0da1161a918ac2c045055cc27355e139aaf89cd5804a62b023024b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x7c664a1542230f956f87437603a1b8a151c380a8e1a87436fc2a385c1d0db40e86d996436884e302c271815138c0a074355c3a1aac1d0d2a2b8b6d15c5b644e30d6282ae2299aa087cab88ae4bb85725db139ad713cf5b43a1b88151c3f138c0994cd5003272e8193973299aa104c4ec82a31961518d10a8c6385463042a317813136f0989ac84c4d68a22efe543158299aaf94cd5803e55cc53355e28937393ced089e76821937c10c9be0064df0c326f841937c62006a3864df209e76881937c708803288c041c982acc090af818865412c766846049a39151215877912454d8922a4e2c393020069f08c041462194a23024a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x405e98202be20e86eb05471a43a1bae452c2c219cfd9a0766cd03b42660ff93307fd1983feccc1ff8640d750989d604c4ea82627561313ae3189c80242c507451dc1100820b879a05462502a3158600b610989b484c4d9c2626d013136b08800e03c8b9c6415063208f204852017c29f0b83ff45a1f85)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0x1d0db60e86ac95c5b6cf01bea1542320e86ed05471144e302e273542340ecb9a07668cc1fee660ff63307fc04c4ec426275e1313b80a8c6b04c4db82626d851177d288bbe1dcd48ca24dca5126e43a065c9d032e8e81976131352288bc09449bb02626aa63139b3189cd1b92420e47ed06a264a3513259a89930d44c9a6a264e2006a41a899402a84586a264f08803488c0420d81f20090afc1886549c43fe046049c6e1efe370f7f9a85cf8d42e7e6a1740350ba09a85d0cdc3e006a174208800f1b026f41214846a17441c8ab08ac3e2cc016b8600b5d288bbd1445de0a22ef251177b2893711449b80a24dc25126e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x480799964342cb212ae900f7a0e86ee87436dd1e2f501d0d5b0e868495c5b5d1816025725d945858b220296d021fca810fe64087eda043fbd021fb2810fd0428ba7a145d410a2e9c8517514318b1a0cd60cf4504e85266742933421499990a4cd2810fcd4087e62043f2d021f9e810fce428baa2145d4d0a2ea4851756428baaa1499c90a4ce285267042933a21499cd0a4cde810fd84087eba043f590a2eb2851758428baba1499dd0a4cec8526754084ec204275d0213ac8109d24084e8a0427410213a88109d3428ba5a145d290a2e9285174d428ba62145d210a4cba85265c42932da14997d0a4cbc85265a418bd9a0c5ec9021fc4810fe14087f02043f91021fc6810fda4084e5a0427290213928109c34084e1204270502138a8109c43f92bf1fc95f4fa54667a2831),
      (16, 0x2c86c61643685201b18900d0c2c868116433d52019ea900da148068116433d1261c50930e2a2c84b8a403a7d201d54930d26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 0, 5, 5, 5, 2, 1] 6 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x12a1466950a82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x4b85bfa5c2a192e1702970b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 0, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 5, 5, 2, 1] 4 8 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x980f66)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0x35839c5ac1c32d60e5f6b07a3b643a95b21e46d60f8268056e2fc9e35a834e4d30ae868053433838759a1a12cd0eb15393c3b28df25946f94bf2785651be5afc9e397e4f1ec82dfa6416fcb0cb7e18c765ec53b306196fcb14ecbd865bf4c02c1e5f93c82fc9e517e4f22bf27955f93c52fc9e497e4f2cbf278b5f93c62a49f2d4e4f02a727835393c12fc9e4d4e4f00a7277f59084e294b8554a5c28a52e165a95f8294b84d4a5c20a52e0f5e8561a9c9e1164175c9d027d5e8765a94b839742a2e9d027c5087c32e429956c5828a52e115297092d4b041641fdea52e1d52970e2c035dd4a5c2eaf12d64e813f2843d195816c8a52e1952970c294b8694a5c36ab0e865586eeaac43f5524f98a727895393c4294b8794604fa9d027f508763a7c54f53a05009b0bb5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xe00f236e87a8b78a949ba54a4da0f51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x106156d8207ccc0c536a062c9301129659061a3f80219d85be4f325587c16f83e0b7bdf405d2de0e227e0139be80bc1f05bdaf62dc77c16f63d8b715e85bb2f316e07992f03c09d29de25e0de29fa7616d53683995d618ece813a47409d1b98002dc92242e208ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x24011832008c08f047bc5822f63812ad1a09618d04b5c6825823412bd1a09698d04afc6825aa3412d11809c48c04e0c60272630138b1809c28c04e5460270e3013971608bb8a047a440002e100000e600138904abc400071c922330f08b98604a7388236614129b080017)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (90, 0x2c0217f6243beb10ea94bc44bac01df12939245815dad78df7ab8b0c4f325649c2c1ace160e270b0735a2951ac22c2561160e70b0833858449c2c12ce160a270b03b38581f9c2c1053d519e524fe54d5462a6aa30d58b6b29aa8c0b2102aa5aa9455103daa636192927f35905d24b00ba560224f2c03e1508796d402bb696aa4f4f548da6aa46535522e96aa74a3027196017452414668e0882a10eb04f8aa028c0eba78b0493c5823a2828c3783886840709410ff39f01ba4f15f8678b00b2927f59e2bf04a49cf678b0093c57df9e2c01ce8b76e745bb53857bd9c2bf52c8408164203f2783f49bc7004d19f1668cf8d321d4a9921db4c015ba5e576f2c03d89601eba843621421a0d2a1a6d949c92c9e0fda4ac9b7220297)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x1ba1f5cde2a546e954cd924501b41ea0ef13036f14fdbbcb952c92264da0e64)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 3, 0, 4, 0, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0894
