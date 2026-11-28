module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2318

private def images : List Nat := [
  0x5157309046464f3424e10094bad8912a963008893d91b11c09b1558184881a4820056ab54f91a0e40815b308a040d523ac24366ba2a4261017820ce14117200d4935cb0114c408d4b45d3b38d065260121650090651194941d734a142004ebad0d14257200c8a35cb15112200cab3e0d448d06da82011cb3524820050bb54f7100a9d98612291040d6611c244aab71200ab15791848028547118644ad1448d06d2c2011cb9204a7d2c60119162a8271016920d0bc0d263aa012165b40d263aa012165848d463ae0121650118a71856a4910048d463a0012165040d263aa012165038d06526012165100c4bd14883993100c4bc91073154008c8b308e84954b284c8a286011d310086a290c74257711804d616508d230044bca08531d5100c4a21528399600086a284c741120284c8a286011d30100a9b9861229110086bca08531d562ac28100ea20d2008c86114e84a976100a9bac612291029828100ea20d20100a8b2861224f611c09d9558184870082ac0d6629123080aac10e232571180e9220a232d530808aba0c22a57b11808d153718481100c9215033a97059d511a0c9a565b80c492050731541dab25b6057a0c088086a2856639127890a91814b3090a880a8190e2325705a8f22a28934e3b080871a0c22a5505e8f1224a89da5052cf1224a89da5a880871a0c22a57900c4a205073156991808d95571848a0086928566391005e932322672d23052d32322672d23100c4ac1167315210086a3156741120114c92054b38d000906a289283996100869291463a163004492214531d60118a8184eb5112000c49205073154011808d15371848000869285463910011c09b155818480080a8190e232550080871a0c22a55308089d9cc22a15008c8a3096741521100aac10e33257a80449b8d042996b00449b8d042994000449b8d042994100c49d9d462910300449d9d0429941180ebc90a23215b205383aa033165a101682a42331e9032847185792910359d3442a02316314914742e0229a714954442e0231e7700829b15681914a298271017920d00205271a04552ed600828d1567191203096819c2552693599383aa0229231515682240231e7a00828b1567191204dd511a04626eb3519175a602292315a1552240339a534914742e0129a53100cac1c812ad33100c9bac812a91638d09daa012165740d265aa012165640d2abae012165a100a7de461220d055d711a0c9a565b100a8b2861224f05e8f22a28934e3355cc10090ba553a284c8a2c6011d37298281016a20d27100a9b2c612291b298271014920d005dd52326682d234284c8d2c6011d36100a8da861224f,
  0xba0517526033165b1012542a2331e972055942e0331657205385aa0331655101684a82331e95101484ae2331e96101654a8233a296101454ae233a295101265a861220f51012652c61220f00904ab8d092996510169b98612291232c08d153718480118692854b391010088a30d2541d6019c492050b31542004a7199044a97940d463ae0121658205554ae0339a52004e91a08532d5510148b2c61224f4081271a0c22a973399385aa02292330808bc24c22a8f1511674240229a71515644240231e71215684a80231e7341d544ae0231631411275aa0229a73080a8490e2329725152732c0122275308e9d2c201a09118105224c23ad5308087424c22a979090a81817a308e24950652e0121e71180e44a0a232d501850b31c444aab0184ea32c44426b1180cac1c822ad31180c9bac822a911519642a4023a27059d311a04626ab041d511a44626eb7080881a4c22a97800c4920567315480044ab8d24299660086a2856741121100ea2988342d314a1752280339a51100c92a8833ad11100cbc94833a91640d2ad9c012165748d465a0012165940ce5d6c201189042573090aa3da533291100969a54f04a903090ab3da505a93119cc8a56503ad511a0c9a565648d4bba0012165159d50120c99d2b98086b284c741141ddf45b6458a0c0a900a9b986122d1aa9828100eb20d29900a8b2c61228f331d510090ba55333a0c10092ba555332d31008eaa551b0086a284c741128100aab986122d39090a81814b308e1d52e5de079b08071a0820056ab552619d020056aad12059d52326682d23059d3511868552360086b284e84914a91c09b1578184871a1220056aad0d448d06d6c2011cb1291630092a3d911221230096ab54f1224a30096abd91]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0xc19530e12360c19520c19510d3be40d3be30d3be5008e1b0c26510b862f098ae90a9e61089c36098ae8089d9607344e008af3048d56066289066217057387048d55021da10367b402324901611a008af7016119008af2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x17989a17989b1391da1649cb164af51fe2f91fe2fa1e08f91d454019e4cf1cf2391b67b219e4e519e4d41a4d2019e4ee19e4e618c9c917a1e01627ad15e4a914c857139eb410d0aa0fc64d12a6c311689810c72b10d0400fc5e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x2285b12105c320072820072c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x4b2d6b4aca604fda864e64ec4d691b4b276c4ca79e4ca7a14b20d84aca6d494b134927ab4927ef489d78489d74489d7647472a46ee8045c60444e2924364b23e1973089b1e089b1d089b23429b3b429b3c41196b401d62401d61401d5c3f1e583f1e573e19723d473a3cce113bc5e63a16913a16923a169339169e39169f3916a03849492a930b37e917369dad35135834c94c33e954321d6c3103703083a72f83632e84522d049c2c013b24933e2b206c2a8d942908ae290ad627933c28935e28934028936127933d2793372680d9250634249251238de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4fda7f72304d6ebd6171704c70f3ce6eb1ed6ebdb56feffd0096b80096c94aca194fda316ebd5b6af3b46ebdb14ac9e26d69966bd4356ce22d6943a26bd4326af3b56943e20096ca68679f0096bf6852f968531804bdd26538e95e9af5672af4369b36351708662adb6538ea64168f63030f62026962026a62026b62026c62026d61018c61018d61018e529d99606954529d6c6053e1529d9e529da45f4cc65ead6b5e8f575f51295e9af752b1e6369c7c3514585d7386369d9c3516c45cd995529d9a52b1f64feccf4fecd15b6ccf321d6e529d6e52b1305af209595adb529d9f52b246529da552b2523083a93083ac5682cf5682e13083a65884042e845156833b57055156833e558d51529da352b24c54738653bd4c529d9c51046e50811b),
      (20, 0xd2adf77286b0d2add0d2adc0d2ade0d2ae00d2ae10d2ae20d2ae3751f94751f93769601751f95741cda0096aa73b8ea00968f7236a14aca7a4aca56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x8290db0d2aec0d2aed0d2ae70d2ae80d2ae90d2aef0d2aea0d2af00d2aee0d2aeb0d2af10d2ae40d2ae50d2ae6818860808e67751f9b4aca187f3d944fda286ebd597e72796ebdae4ac9e10173857da9396eb1e77cd99e6ce22a6944756943a00173820173936944ce6943df6867a40096b968530168531f04b23704bdcc7a3f5b7a3f5a7bf0916943de78457b04bdc17a3c2b7951f1784567)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x6852fd049d9d04b23e04bdd1881d77881d83881d7b881d7c881d89881d8a881d94881d90881d95881d91881d96881d923cce0186e11c8cd5588b73d303529e88318b8831918831928831a18831a28831a38998c78998c58ae2bb6943e578457704bdc689a4a68ae6d478456489a49e8831978831983ccbbf87480e4fd8386ebd5c6af3cc6ebdb23ccba186f3ca6eb10f6eb1ea85db586ce1fd6944786943a30173c56af3cd6944d06943e46867a30096c36852fc68531d04b24204bdd43ccbc03ccbc16ebd5a6ebdaf3ccba20173b06eb10e6eb1e885db596944766943a10173af6944cf6943e10096bd6852ff04b23d04bdd084b51584b5117bed656943e378457504bdca7a3f667a3f657bf0926943e078457d04bdc57a3c4483f302784569),
      (96, 0xc2af80c2af90c2afa0c2afb0c2afc089c28089c27089c2c429c95429c9a429c96401c26401c25401c1f3f1e423f1e3e3f1e3d0e1fa00e1fa10e1fa2429ccf429cd1429cd03f1cca3f1cc33f1cc2474a7b47503f94b42694b43697f4f196d3e944e28f94bea895f4f394beae93628992982f089d64089d88089d63089d66089d87089d8c429da0429db9429da2429dba429da10996b6401b1c401d86401b1b401b18401d85401d7f3f1e633f1db73f1e623f1db53f1e6192982e913ec891421d3d4bc23cce383cce378f18896ebdb09134709044e38f21cf6eb1e98dba838dbab63cce0c3cce0b3cce028ed3c98ed3c786e11e85dcfb85dcf78cdb5d8dc16d69447a6943a46af4416af4c20173ae8dc1a36944d16943e60096be0560f50560f6),
      (96, 0xe12d10e12d70e12d50c1a9f0e12d20e12d80c1a960c1a970c1a980c1a990c1a9a0e12cb0e12cc0e12cd0e12c80e12c90e12ca9f40970d3c3d0d3c3e0d3c380d3c390d3c3a0d3c400d3c3b0d3c410d3c3f0d3c3c0d3c429f40980d3c4e0d3c4f0d3c490d3c4a0d3c4b0d3c510d3c4c0d3c520d3c500d3c4d0d3c5384b50c0d3c360d3c370d3c460d3c470d3c480d3c430d3c440d3c459c11cc0e1fb10e1fb30e1fb40e1fb20e1fb58998b90e1fac0e1fad9ec1fa9ec1fd9ec1f99ec1fc00a0d79ec1fb9ec1ff0d42009ec1fe9ec20100a0d69ec2007a3f640d41fe0d41ff48b18c0c2b000c2b010c2b020c2b030c2b040e1fae0e1faf0e1fb09d1f2a9c1eaa9b1f7c9a9695489d849a96989a969c489d80489d82999d8d999d8f0996b79838eb),
      (19, 0xc1aa00c1aa10c1aa20c1aa30c1aa40e12d90e12da0e12dba01a8c0e12d30e12d40e12ce0e12cf0c1a9b0c1a9c0c1a9d0e12d00e12d60c1a9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7cd9a04ccff11a500018f5ea4ccff54b16c21a507e6852f84cc6dfaf0c12af0c13ae06f02b130b4aca6123c6b84e64ef23c5f62b12394b1af74aca624fda824e64f14d64054b1971ad8a97ad8aac4ccae84ccaeb4ac9e618c9eeac861a4b16c4a69b3017a1d617a1d717a1d817a1d917a1db17a1da16275f1627b61627b7162a45162a47162a46a746f43ccbb63bc5de85db5cab6759a83752a746f5aac8093bc5dfa9d0d0a9d0cfa8375127933827933b27933a279339139ead139eae139eb0139eaf139eb1139eb2a6999c4aca7e4aca6f10e46ea74a02a6971012a6c24aca114ac9efa5e8da12a6c04ac9d212a6c1a5d3c5a3aa147cd9a2a45436a3aa151168b1a4543fa3aa130560f2a24642a146aea146bd4aca6e10e3eb4ac9ee10e904),
      (96, 0x1649d31649d4164afb164afc164bea164b336ce1fe164bec164b35b9e560bd1d9b164beb164b3468531ca749fe3ccbc63ccba71fe2f63ccbb5a5d3be85db5bb2d9a31fe2f81fe2f70560f36852febc0bab1e095f1e09601e09611e09621e0963bb45571d45481d45491d454a1d454b1d454c84b513ba4f567845767a3f67b9e47b78457eb806cbb806ccb806cd7a3c451d45691d456aa74a004aca0f4fda29b766254ac9e5a5e8cd4ac9d0a5d3c07cd9a17cd99f6ce22bb6f6d0b57696b4f550b31d720560f468530068531e4aca0e4ac9cfa5d3a8b2d4b9b1f5891b529c7a3f5cb0d0f078457c7a3c2c7bf3017845684b1af54aca7c4aca634fda814e64f04d64044b1970a749ff4aca104cc9bb4cc9c04ac9e7a5e8d24ac9d11a49ed1a4ffe),
      (28, 0x17988e17988f1798901798911798951798961798971798921798991798941798981798931391d11391d51391d71391d61391d81391d9be988bbe988cbe988d1391d21391d31391d4164971164ac34fd839b9e55f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0xd2863bd2863cd2863dd2863ed2863fd185aed185afd185b0c28dbcc28dbdc28dbec28dbfc28dc0c28e06c28e07c28e08c28e09c28e0ad00627d00628cf05edce0d85ce0d86cd0d7f751f96751f99751f97751f9a751f98cc9f62cc9f63cb9f3aca9276662ad8662ad9662ada751f8d751f8e751f91751f8f751f92751f90ca949cca9277c54601c9be98c8c9c9c09788c7c5e3c09789c097a4c097a5c09773c61202c54600c4990ebf1915c28dc1c3301dc2a080c1efa5c0982cbf1afa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xd4859ed3058bd3059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 4, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2318
