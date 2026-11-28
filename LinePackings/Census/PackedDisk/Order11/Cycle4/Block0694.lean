module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0694

private def images : List Nat := [
  0x104a43992a44e4031d41193382c041290ca424f3808292154741a791808142ac53cb49c1c65b04022440341c442eb26808c33942ac112300907090bac9b012292018ab7300674260115a850004730464ce0b00948900c56c1c0408c09418472c02442403156e618028208e6caab01146131d2442a201910229b593c402214683e9268152120806c0ce00046411cd9416201208339b2aac00138c462e1348a0041275629e700a089180f5118255112201b0339848d26030d6e4388ca4c061ae08101d3a110b8b4ec24dd50186b82292838cb608044808e34142ac90d101d0a110b9b4e202250229b579d12118158308e59912850405b88c1224aa1811611c06508a309f2441c0342446228b18a12450c07a88c440c204a8c229f071840ac944435d56009034d42456507196c100898180e24aaa62470a18409218453cc07428242e6d2c0ce954022b50a71a70a80456a14060888a49d051e0245240315ae5a0d0954022bd4c019c462053a2a2e808c09d14462510308159308a7b850a4c062ad89750c204e0a221a0718409c1444341230811728886890081a92639650088e620d3a416280104ac98a79d02942a0315ae5c052754062ad8903980240d350900141d3018ab62410308124308a7894041a92741a51200a24a8e644f0754d2201a8128061115074a8c480823218ea4a0b5080c2229074cea00a88231f289dc0356046224b1a994120807c8d084846055ca23122029123419479402028889399138808848ce551a5000ce8118892c60209865520e9a5546008814dc680044a28cc7ca290494022051619c402848932b033880608d2551c88100a3098e92215001424100d819c00280440a2c338062094e8524868086509cc92291301c24309582a42020ce51274644806094e35648800867404a4d5932014ca205371a10a49c65b04022404331c2526748900c33942ac1120114244995819c60120e50ab243404608d2551c88004623208a494f00904538d593220941c65b0402244850092851867094c01248a38d0201ca61851a22468200293a8a23002311c854e8c8900c550c27c910019c462051a2a40121523022c238006114613e48800827194c942a9011c2331558224664c40ab944442711baa9615660345230110511d58cc6eaa58559802702b334189595e291008540cca09809d0ce54525031c451851a224014144331e8950111ba69615660522374d2c2acc0,
  0x80833944acd9150988a101179a51ab24a3bc024141264147780482ca2ca28ef00905201ca618538a2948b24a3bc024148062a86145e8900ce231029c55400184518517a24002848201ed342123080ba3088780825228c849e79c59570d2032ca06464f010675201164dc3480cb2cd91a3c0419d48a3232780833a90c74e9101067521d53005364104501c600a6c8208a0104c3515074d201118a81a54726ae9b22020cea44d8eac06901965a3a6c880833a90010144921cc89c0e9b22020cea40082522b2741a70080824e0c53ce00458f01067521d330815828886900a950483b60e1201034aac72ca403154120ef94004138cca2e134a053854043bd4c2028a909076c1c814255010ef530808526241dae59012854483b5cb010ce832a892c6814954010f16388054a8241df06900ca4cce1ae080105242a8d83cf49280440a2c338d09ba820258451a50750404b08a12250a80c55b98022a921193163848a42403156e61802921d02b6ab12a88900c56c1c0229941193374250308144308a79a12450022bd4c920460560c2396201910550af93002331c45267488046a308a4c64f8080e34aa962ca285512301ea23014911461360870a15448043bd4c1224aa00878b1caa4848201b0339424328021e6e8008e341426c91450914900878b1ca0128c120f193e002398690d7443a8c012069a848740c40558812a6e202066551258e0693aa020d2c5008a309d06a25501844541d3a312e0128c3406b92006811c25266ca0048548043c58e0124aa08c98b1c014112010ef53102a42403156e60044339489d20d2014ca08c99ba02028c8239b2854022198884e8e5a052854062adcc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 2, 0, 4, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 4, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 1, 3, 2, 0, 4, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 3, 2, 0, 4, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 2, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 1, 3, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 3, 2, 0, 4, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 3, 2, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 3, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 3, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 2, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 1, 3, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 3, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 3, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 2, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 2, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (16, 0xa05ec8047e60263f38114b1008a58e02430cc023f340f1fa50180c8834ecb4146508090c32030a720144c48060320011f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 4, 2, 0, 4, 2, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 4, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x94e1ee3f32d41f99719258e408eb1f2442856212d3b901e2387e2b243d8ea21ec7508e9895072b606362ecf1ab8cf095c6786650b6302ecf17942d8b4220c4c2cf22b2f8f10092908049c4530912264d5c12b8cf85d2e442e7eda172f8210167b08a120c405a201e592b0e839d86802f430c67a175f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x542edf2994371417c709d230e4d914d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5eabfc2a9850554c27ec58e9161c74f305c8997e12ccbd58063398652917dc97707646a55f0592b1d1a957b94703a86a57055c45e22ddc28168221895296a572d8b2c95db5623bd4ae60515732d023834fd58272aac13965530a11a95c0954c280a381e5352b802a63a7d4f10566730c9522fb9a8e079d3e4b76a126c350936127c96e53e4b7aa126c44f92de27426510502ca9020674d40c4a660ae12ccb9a95296c492d2d24081a11c1a828c007a450016a2476c4f2e02e8765b43b33582104f9505036a82817e4010879f818bcf803647a061b3cb81e1d6220cdceb707666143ac4421cdc108e0cc506877f2352b7e1a1dffcdceb926d52703234731a95be8d0ef1c68775e339864191a3e0c40bbc6017342f02a39704274b69b425b4d562da6e216d35dcb21c805702cb),
      (92, 0x4f9f0627cf8353e7c1c9f39ad4f9cd7a7ce6b912881689404f3cc372c290176130715072af983957e970abd6090935032f0c4f9f00a7cf8093e7c009f39a547069f3f4f048ec8a9e766404801f763fde271fa782afb1d057da1bd9d98af1f6c4fcf9113a6633202497ed1582010f688d66eaf45bd63a6524bcfc92650e5609ca3cc40b9babf6ef15af25bb9552d044b16ee3dcae605077c3b60acbd7853090aa1419e50a0cea85067d330ef2ec3ee60f2cea3ac106dd608388c00797481f2b982135ca1040e204347043b4b797bedba7ee4da5fef6d1ff4b601885b00c24d608256a0815b480f89a01c1ccf0166663303254a5b524bf6aac100947054cb2e3a31931d36a7882c4a94b5a49696524ca1e925e7f4706a1238350158272ec7094f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xa9258f5413a429436fd4e1ac5a70d632b04dfa9a158f4a1dc1a338abc8182de9104674510a4a338af519c7028a21514267f1a0c6314b17f7658c0212c60a29630374b17ade58be0f3f85069eb4efce853ea587fb72c400f96207c4e038fe6e421b351aee9a8d76ac46e166415df2c601c96303bcc455be58be492f65fb96201b49d74524eba78ac0fed7b416dc9d74c64eba21275d3a93ae9eab04df640c16d2b75ce94b94cc9cf69e4e7b7324526f5bb8e1ad044d171188b1556ee5bb8b42d0446d5cc096ae659d588ef748d5ee95826f8ac137b90305c4555bae3f1fa11556f08e4751c6a20fa30ebc5177447343c01c555bccd0efb91555e8343bcac555bb624e530d806258882f1444179a2208205b4dc22da6aa16d35c9b0088e5702c6420806254b7de1e16d30d00c2),
      (38, 0x2ca21896510c5b906bb5c044f2d83ae15d1d79b8088edbcfb92bac86f5d62e6aea2b85b10f76ba87cf6a3c0fb487af5a43b7ecc1ee1650c9cb1046ed6867a2c012515a19df3b0e151d8f6b8ecba5f5e5714ae9ed8568e0beb2a9395719e6aa95e5554b3fea49643524b23a82747d492c82a49645524b1f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0xc712eae38975f1c4bad8e25c9c712e5638972f0c585f902659c8132c6687693204cad902657c8132ae650da70492138e25d8cb1ad8e3897471c4ba18e25d2179535e50092328049392035fc712dde3896ff1c4b7d902645c712dee3897031c4b798c48f4c62479e3123db1891f18c48f7c6247ae2c611b12023b8611a3bf24776144c9f04920d805068bf2477df011b6f4093c542ec9299434de43c9aec011b74913f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (39, 0x129c3d87e63de3f31f624b11211d63db6050ec425a75d73e358fc52a75afb24395adb1b17670d5c6384ae31c33285a1817670bca16b560f3a2b2f8bd10a5a688532352fb37a6501a12b8c785d2e382e7ed7a23204d2bec9e88c85340b2d41d070dcf006e0618c942ebf38542ede299436941780f3923184d914b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0694
