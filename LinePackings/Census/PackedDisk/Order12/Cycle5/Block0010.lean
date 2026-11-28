module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0010

private def images : List Nat := [
  0x1100a952ef3b60850900611d699e3414910019cbad9840184e232d34c68a34a080094fbd5840114e11a15bb648122405119689df4019c222a978a66c1009044ad569dea1008854ad579e2c0118232217aae6e14a080114fbd58681a407119548d7784ac23008caa56e44ac23008eaadb000904332978ae6e042823008c9a56e85a461008aa3da8042461008aa3da830808742ad2ae763080e65a6b2a6341180e442ab2b6f21100a44aef3b6b012a8041a17695f210088542d569df2009005119489df20184e511934c6f401142619d69a634500829221569df7000825221569df250a8c011c99de060088e342ab6de48201d6532678d102010d01224d7de8a20196552277c902201cc55a678d10230212121a57de8a10112341a55d6ce1200683aab2b6f26580271a0b2a6741200492a8f3b6f012004532913bef22019674d235d606010d075aab1a66c01048942ed3be8a010d063aab1a67601048542ad3bef2011521220dad9c60118e342abbc90295e061008aa3da81008c552277de4812a8801a0dbcdc46bcabbd64600911ab4abbce060090f7008c855235de461224a01191bd5c60094c011c99d6064080683aab2b6f2008ce232698de8a30048849a55d6ce011c61224dbc68a00912229e78de8c1008a449e76d6d00080643a6b2b6b0022461008ca45ea011541224f6de06b4040719934957595040419d7595b01228a011919ddc6201d664d233c68a452461008cb45ea0288e11a156de48038c222a978a66c142480114fbd58681ace011899d14202040819d5595b20188c12a917de4804a061008aa3da820156732671a6b0342480094fbd5848484071995495771291201a0dad9c412250019cbad98444840819d5595b7008d023aab4cecc01048342ad5cece2015465a271a66e0184a232914cece92040819d5595b771804b32691aeb081804732a91aef21200482a4f3b6b6338028224d2aeb66588071a1558d330388a309126deb002040819d3595b504040719934957512806442ad2bef20088c33a695d6d001804732691aeb040a4a01191bd5c62028a1220dbcdc6201521220dad9c62018e342abbc9020114c119d3ade080090a011919d5c604469acd860114f0118e11a0bade480128c119cb9de089a46bbd5c6011919c469add860114f952061008ab3da8000ef8c942011892018e11a0bade480104a652274cece00910019cb9d184000c222a8f8a66c4cc6bbd5c6011910104663a6b4c6f49c469bd5860114f0246b9d5c6011910006b4cdc601191000698cd860114f2014c119d3ade082018a1224fbd6060004a011914cdc6001023008e9adb0002061008a93da8,
  0x408ce595b0142c04115479db230812442ed2aeae1181465a292ae6e100cc22a917de48300901224d7de8a1298801a4fbd6042004c75a695d6060118612215bbe4aaa46b9ddc60119100904332d19aeae3008e122156de4a1008833ad35c68c12280819d7595b2019c412a91bb6484081484aed2adc62004a332914cece44ae23008eaadb085aa23008c9a56e44a861008cb45ea84a861008ab3da8942e23008caa56e5101465a271a66e011429221769df430090122576be8a1009033ad55a66c011825225779e3410088342d56ae6e942c23008caa56e011c25229789e6c5081444aef2b60620052652f14adc64081285aad2adc62004c33ad34aeb0011429221569df73080a9228f2b6f020808542ad3bef21180c83aa92aef21180c75a692aeb01180cb52292ae6ea094041a17695f2b1a0040954795b21100e532693c6f41100c552293bef2100c4532d38be883424e01189ad942000861224d7c68a100c442a917b6f29c4efad94201189008c822a8f8cecc91a0040956795b4100c4532698bef400900819d3595b51008683aa95b6f21290c011d3ade06028941224f6de0670082322576aeb03080a44aef2b6b01180e942eb2b6881100e532d33c6881100c552f13be48008c822a577c68c30082822576aeae00906232d38be8a10086442d56be4a3004483ad55b6480118a1224fbd60600900819d5595b2000c412a917b6480094801a0dacdc400046232914be4a00086122156be4a0080a44aaf2b6060080884aad2adc63080a8224f2b6b6100c442a577b6b06008271a155a67690900819d5595b70205222a8f3c6cc01a0040954795b200044332914ae6e100c4722156ae7630044732914ae7600082619d35a6340309674d235d606922823008ebadb0ac2c23008c9a56e942c61008aa3da81510a011919ddc6942e61008aa3da885aa61008a93da89a46baddc601191a100ab49e71a62c1215201a0dbd5c46ac6fade4601209aac6d9de06011c9bc4ef9d14201189042a23008c9a56e02c6d9d606011c950900611d599e364ac6dade06011d384ae23008caa56e008ca232d19a6ae51012b51e71a62c51012a5de71a62ca09005119389df67008684a8d58d376100ab52271a66e01142619d59a636bac6d4d606011d3009005119389df401012551e71a62c0100aa49e71a62c909005119689df43081075aab2a66c600867425758d350389034aeb6d1021181044aed2be8a3080884aed2aeae1181475a6b2b6081180e85aab2b6483080ea5a6b2a62c500829221769df43100c75a691aeb01101454aef3b60802052552ef3c584]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x4970d048b21030c52031b3102802d01803a000021)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x1b8f221909181bad44034cc81a078819148818cdc012c95a17892212c9590783b116824115806012cfb8088c5f148ee613873312cfb7088c5e118d5f0ad175088c600ad12b088c620ad121088c610783d81038e90496ca048af9030c55031b340f00330f00340000220494980ad0520ead160ad0510dd05b0783cf0c02390b83a20ad174088c5b0ad12a088c5d09494b088c5c0783dc06802d06802f058000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x3e3dbb3d89ac3cc7073ba9153a4d283a4d2e25d50e27ce8326c5ff25d3e42e59dc2e5af92d10852f8d302ccfc52cc97d2cf66d28e383396cb430f3b438bdb137c9c0368c613570fb2353a02275f9214e063483bd1f808b1ebbeb3363b71c83db32026a31dd3c30eca82d31412f8d312ccfc62e6f5a2d37222cc97e2b64eb29cdbc29cd1c28e8872a495829cd3329cd0828d39027ce8426c5fd25d3e32475bc23539e2275f7214e032083ae1f808c1ebbe61dcaf31c836f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x2346df61d2f82cd07e234ff52275ea2cd0002cc9ed5996c22349c03368d260e4f05999701ee404234ff15f59a02ccffe5d49d15d4a102349bb5d49e75ec9ff5d4a7c5d4a635c5a81599af52346dc2475932cd07f234fef5bd4562cd0015a3bfd5993562349b91da7aa1d998e0918e01ee401580c082cccaf57126e563bef55ca195449ff544a02539276524a6b5192015192375016b048c9595014214fcd90396f904e351727cd204d64d44d64e530f1c34c54f32e5abd148ebe4b77124a75d6454ae249da3138bd5b37c9bb48cfb7368c5e3483b94784c13f050d320269445f1b30e9b74459bf14acfa149adc2e6f544519824454cb46f5cc452794453bfe4453dc43e43942996742990541196e2083984085543f04ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0x6c494863968e6a94596b05fc6a92726396a969140f6916a96408b068d4d267f5c76280d6660397639685653c006408ae6396a76396896280d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x874cb08394498c497e88e4eb72b69b72b69d8b09b98a4de889e67788e418874b0e85998286923d8599848596dd8405cd83949b82ca1b80bbfd81125480bbf27f12747e5abb7d0fe77c498072b04168d40e7bf3b37abe1a79507f70f59378c6dc77996076e4b175463a48d12a748c5b48d17473eccb48b70f72b04472b04371e89c64091668d4d470f5bc6602376603ae6603986f822b3f04d96e264a6d0268)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x99dacda5a91498b05199d9a999dac5a42af3a31f9c958918128f22128f649589c0958919a28f5ca28f879588b1a28f5ba18788928c55942934935cfd928c5a928c58a05b487d108397e62198b04a9ed2f99ed3187abdd279507e9ed2f878c6df98aa139fe0f275464248d12b748c6048d17573eccc48b71098b04f98b0509ed33391095968d4d59d70fb8f02638f03bd8f03b99c822c9b83f66e264d6d026d9a5ad17d313f99dc8e98b04697dad2968940128f21128f63958ae29588c8128f20958b04958ae39588c9928c52942933935cfe928c5991092568d4d390db838f02438f03b30780b48e807f0780b28d805f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x8394b98c497d72b69a8a4e0ea8efd3a9c9d1a7a6c0a9c9d2a62ad963942f8c497b72b6998a4e12a8efd28394c78a4e3a8c49eda7a6c182d3c5a62ada63949182c6fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0xc7dc8eb0ad9dc64e7f88eed2872d9ec64d1cc46887c56440c4691d8727cdc3b78885a79485a79585a0deb0ad66c25adcc14af3c14b1280bd4ac127aac127eeb24945c09327bf68d1179702be1356bdc94bbce953bb1b06ba8243ae04e1b9036fb80408b70554b683671683dcb5049bb4013aab9322b11b00b369167c1459aba073b20d9cb11b2eb0ad69af8f556908b0690ad8aa00d6ae04e0ad80d6ac05cfab924daa00d96a8de6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xa9c9e7a9c9ef8717086ac980b12d99d5e9ee6acfc86c1327d9f5926ac6b5c564426ac5f46c124ed88d3bd789d3d789e8d685d0b0ad68d5e9eb82e3b782e3bbd4699682e8d282e8dab0ad6ad354e2d246afd246bec7dacdb0b12ccd6cd6d15ad3a42af2488f6412ad4412ad75a2adaaa2ad6ea2ad6dcb6ccc12b710b0b12d929b34d06f44929b0aa8ecc3929b3a929b3f929b3da42af4929b36ce5126cc9b099ee79f1796bfbe16c248d121cd6f44bb1b0aba8263ae04dfb903dbb8040c9b84c1cf840b1683d89b84c86d022307824107823e8d80dace4cb1b0b718cd6cf5ccccb0ccad9ecc8f8212ad43179442be144bcb6ccb12b70fb0b12e929b31ca6953929b06ca53e0929b39929b3ec98237ae04deb903a30782cc07829e07829cc88d4f),
      (14, 0xda6621b12d9bd5e9efcb6f34871b098c766dc46383c56445c46408871993c3d1a485cae285cae3a9c9e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xf3926ef0a9349ee7cbef45fff76126f6e4d4f5c64df4a914f4a916f4a9159694ab95942195942295948895948995940c91149b911449f4af8cf3944a64149164142ff2c5d8f11201f0a933df64baef45fdee19f3dd1905dd1906ed940fe68959790f54792d68e3ccc2e38f7fe3ad9b794cafe8b6a0e3cca6eceecb79312d794e83e8b6a2e0dc8deceecc794d20eba6c3ea6898e9301d79312ce7bdbbe8b6a4e7bd5fe7bdb39596b09596e79596b195968adb8916790f52792d66e3ccc7790f81792d9de7b1f2e7b0e4e7b110e7b1ebe68925790f56792d6ae3ccbce38f7de3ad99e5ca6be4198be3cc9fe2636879312e794e84e1b69ee0dc8adf6521dd1967de98d6dd1968dd1aefdb8ad8db88b0790f55792d69dc9b2edb8ac3db8ad6db88ae),
      (3, 0x9114c79114b9f8d3b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xfc09acfb1271fa85fa8e8103f90df5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xfdf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0010
