module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0671

private def images : List Nat := [
  0xa4248135c401960019d0008ad42880609145424f380020110a839872014235192839202094c33a349a400208ca64a0e48040520d0649e5000445198f9452000048229b079e48a284f810066808612a0e951895304022292838e202206512ae64c041324853a9139810129c4951890088672913a41a240212229b579c062090c75250589480128c941c7010c253992a452ea80d02311258d426510403e46800868384a4d5932028a6205371a040298e40ab0348805518814dc683a803408c44963ac26e3350400955849026b88032c0412a4663eb1480867304a4ce91409549100d819d2122b02016e33002549040360674a14409ae200cb009128100b7198201a08612b253d0204244536af3c040754885cda73008e82855921a20114871a9283612a204d710065c292409ae200cb00904640d2a396600a0e5125462404609145424f38046229c8a4a0d01142351928392010110229b379c02500d243a0d28a00448ce551a55091461813712040398a30a34448806514613e4883a060125553123341c01564c520a0341c440a6c5504a40092a41cc38900548d0651e540a5451811611c06088a33a349a448500d493a0d2818411954941c9019c01424c520a0700d02311258c0a10088941cc38050920c07a88c85648135c401960849026b88032e70ab8cd410025008e1218a952272014c708c9ac2403088c43a349ac04119ca64293489404488c7d627a426e3350400950955c66a08012804508cc752504c1c03488c451630080a8190c93ca084dc66a0801280002844035067008233208a494f01048538d5932202304a33a349a440240c854dcca2040819449b9943080872893a32223018e512b0448403110c752505b0043384a4ce913100c728558224201948239b2855440518814dc680080531029b8d01180e4309582a46101cc41234548440290c3560e99140650c27c9102018a151d241a00219cc40a34549440328613e4884a15409ae200cb0100c5184f9220011a848b1c854802350926390a800c2731048d152a4e237258559811acc6e4b0ab3000234c8e6410aa0806aa1d06115204c0c2184f522001301333951496b30308613d488009014cce6d56901050321537328000184309ea441d50308614548951c0610c28a912a4c0c2184f5220024055449cb69c0e03086145489008e155105cda78d26372585598149446e4b0ab3029198dc96156600082828cc7a254,
  0x14405246136087008a12292741a73004462213a396610148239b28544603a0453648a08c07208a6c2541180ca110b9ba023018e22175848c011188746935b00411954941c94524a13e04019a20188a722928358402a823266e80804339489d20d0100a608c99ba02922b02016e3304603a8442e70698407508c5ce29118088114dac9e2301d0221759344402a4643eb06c1c6ac8022b50a0114234a907312674002ac98a4158404a823262e5a804121cc952277100ca08c99c17040a55018ab7314240092a41cc38048012127314784aa8135c40196084d026b88032c4032a504328f28046229cc952298564e335040094252006a49d069584051c23267058080638464ce0b000824315093ce61020e231759a5402090ca424f3c275719a82004a118104114d951e220148341f4934002090a93a0d3804622994849e911008819cdacd7280914018ab73004129883468e98010409ae200cb00004608c98b960041c66a08012800008c462e0e489003408a6d64f34002411cda4960111c662ab044802230ca44dd0a8900228d07d24d010485198f952260118e50ab0448c0121ca24e8c8880672184ac1521008a430d583a60100c8229b093c02019c442e706a254509f0200cd5080461911a49e0309444426c754020114643e50680823310a8d24f740d5900456a150919d4008ad428046091493a0a38086731029d151a3850980c55b120238c2a324854448800959398a3c1c2954062ad892014234a9073120120069418e5951014aa0315ae581c284c062ad89]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0xa3f28071fa3038fd20147e540a3f2c031f9f018fd000c7e84063f44011331)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 2, 0, 4, 2, 1] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x280b22138fcd8947e98461f8a201a82090b3f03848281c14141216670d092c84859941401ce1e00c4090b36874014c242cd01a125a090b3304859b830256e1213ba0b09040524484242b8e1015610707c583440481401ea090933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1, 0, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 1, 0, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 2, 0, 4, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x5a171a2b0a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 4, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0xe0b63c6ccbb234592f1909548b80318624d822e02e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x155893886689c4334662917c1140bb949c50b24d0be82081969286cc090c4aa4759862225e110c5a28862cc443167920807c0fca1207816da3a2875)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 5 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0xb05dbe57286e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x5a910f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x6340b5b01894d8a4bdcb926796194ff221252580c4b291800e57b8d02f99fcd3c9982bc13615d0331ae49bc16c01b09e1c87522f9f2790a853cc3ca6481935a97c82cd60e96212ceaf5f5d5625c6a6c1aacb80fd47a06e65492efaa49779524bccab25fa5492f39d4093cea04a275025f53976da91c635466386a028403240de278c8353a0ad45c07e64d837fa605cd4f80a90977cb549091a2460035289b64836c8041a8dca5115cd289b76648194313c45a48b34122fd548e80954638bc229b61110d38e877782428a7ba0db7ad0028667e07c23e02ae9701facf40dce79017b3b92f11dc978cee4bc27725eb3b92f61dc9980ee4bda7502503a812e9d40978c902ce696f853940ad1c53f6cdec6706d5903352d209a5be30cd03506481bd3128171815e90bc0cf05c07f0),
      (46, 0x114db8eeb82bd74b82e20db415a51440e67c1c5f234daf91bc99665b2b926ed5c9377ae49bf5ba70ee72816d6d2d69229b6accd02d4d75abb41b6cf9920721c85f86b925f95c933c2e499e9c45c7ce171166f9426b74e23ce50354da59766c3e3699a069daeb5accf33b4443472b515be5a4f3dad0788d5f0f64b3c59519a3ddacb158c4424a4221a4e510d210c856e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x11726448b9322c549bd62613711065d78710324358a6114dc050a19188140beae49bba104196b926f15c937f41836e9ec856af661f582808ea29b7bd4627f302817c4d8358c0006c5fe4bba7502527ec89e3ecc721f62916f614cb7b190d3e24649ec2974f5433a7ab12d3c80398d2df126681a578034530c39adde011ced915f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (40, 0x9c9fb9cda1eb26b07fabe46e0659983b2ccc65724ded182a6d3240e3cccbbb230552f303fc3658aea32c57065e55672f2ab590c1674b56609740cceb600f2952c87a79866a52508b2628689282d51701fa646012e977ce1490920c860af9289b7e6481928f38eb248b3563ae2ca922cdc4638bd4681622301f01180fa5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x45511c068b3b74444685c937bd0d66edfb22d541913d9fc8a14f2466e5e1f8d3a9151)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xc99417640c5eef27e156726cab61d07e3e0b2b1655f56726cbb3936612845ef1655f98c58f5c5957c4140d33121ef18702c32505ed5a9afaaa684776726e3c20a93d50ba8aa6c39d50816ca7b030d4d0a1ace4bd567265eb3932fe0c3aab004fab53621dbfac76d50ba9aa6c4815081a9be8819d3d8242a6860d5361eaa9a15459c996af4b4e753624ca9a189de4fc22f27e0f6726e0b61d0e5a9b28ed87dd76a51f2b39370d9c9b8af283517941a5bca0d35e5069eec1ac9747ed5b9938b5c5e1d6bd03076f3c14b61f755a9b232d87dd36a51c5b40093d84459ece4bc16725e8b392f4d9c996ece4cb967265db2812556cb71ec4e2555b2dbfb088c357a06eebaddd35b2dc34f0a32d640fa6ae02e3543deea9b119542069a9e81c74c6082a6206dd2c021e921635460f29),
      (17, 0x11316dcd105e6e8436d7421ab1a10dd9cf9786e40c5eb3908239b6081c20a9259c9b3726505b903179ccacaae543c6b2e14c3950b49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g26879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0671
