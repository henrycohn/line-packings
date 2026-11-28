module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0794

private def images : List Nat := [
  0x10093619c885aab509123008c742b7508103224ca5de501a4f4094465ab14080e3424aa5da52004e3328a95e29200537198aa5a2930815b390a941a5308178214ca49e5118158398ab4d25a090a200d0732d3110179298ea452750094408ce84aed91017a298e8a46715600339654cecc14ea0339654c6cc156e0339654ce2c15e00339654d66c332c2011498d1f28101573148b4ce3b090c200d283975b0094408ce8496db090a200d0732b30114c3091283af561011b514893ce350096408d0951af74ea0231233c6ca71013b3148a44e35090c200d283af50090a200d0732b3100d7a289073133008d651110951af756e0231233ce2a100d642890732b36101375948a44e30114e30914941b70101373148a44e300094408ce8496da0092408cc742ebb8092408cc742ab00092408cc742ab008d45110e84aed3005661152a3e293081242a8cb45e51c532bd18b71804308158224a7dda5a19c40090b6c2d23080e8224aa5da53081042a4ca5de550088119d19daad0185663a70aaca911813732caa45256008e30914942eb100d041156a49ed51017a322e9a467b101162a8893ce33005671192a452b63ac0241271aeb2331c2011498d2f233282011497cad0abcf0b494961002abcf0bc9496100203ac2341692b6b2042c2349692b5f4619c40090b84af475a60231233c68a8d1f3b28483008ca19c40090b6c2f2b008e30914941ab7c4f2bd14961002122060114d7caf43005071194b4d2b71a040090b6caf4008ca22213addaf100d251196a452f61011b2a8893ce37009030916a49ab6ddebac8c8100907101362ac8a44e303cf0ac949610020101162a8893ce3308177410aa49a5118125220eb55a53081563a0895d650289030916a49ed308157220a95da511812441ccb55651181043acca4d65110124298eb52271101042a4ca5de705e02349692b5f45caf56c0c81008e008d161148952ef01152408cc742b73004d44a0475aab011903090aa49f70094e200c8941b504ab17a8483008c11815821ccb4d6530813b31c885565110178214ca49e73d1f38d94d408043ddf38d14d408041d5719d9cd418041cd348d98b71804331c2011499da3433a020118b4d67634a040090b6d1f6322440094d7d23664ec0239271aeb00204e34254bb4ab0204e342b2bb4aba4ee0239271adb07d2eb6c8c8100907d2f38a8483008c0309033ab69a46b1ddb35d60f418041dd734d5cd818045c2f3ab8c81008c5c2b3b38c81008ca094c200c883ad3352440090b6d9f11da354cd8f510066094e200c8942f51de354cd8f510067caf1a28483008c310158398ab4d2331013732caa4523,
  0x1224a200d07329761012a5a2e5a46751017951ec8a467121c40198b8d2f201188119d15ceb7011481198f8da758a4759d98f51006accf67c549610029c4f47d949610028bcf2bd14961002ad9c0241271adb23009650910951af1009571a0895daba5deb6c8c81009051013732c8a44e312990200c8a49f72005033acca4d2b5101165a8893ce3200d24094cb522f95aab6c0c81008e300945090e84aed]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (78, 0x1a6494196492045ef619649318c5ac18c5ab0acdeb0acdea0acf080acf0717886a17886816352c16352709cfaa09c66e08cfa108c666046ea7026342045ef7026343046ea9026344045ef8026345074f9d026346074fa4026347156d04026805045ef9026806074fa302680714aaf813ebbd0267f612ee87026804114b2c1049520fee800fee810feda10ef4f10ef4f20d73990cce0c0cce11045eeb0be8390ab27e0ab27c09cfa509c66a045eec02633f045eed026340045eee02680308cf9608c65f074f9702634106b8eb01d44400c6510528ac045ef50328a902680801c72a01d03f01d3c900c5e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x2e4c062b34262b4f6f2de3672c0bc12b4f442a45b629998828924401ca7b273bea26124825918a25917a24def424d49324deea24d4892392ae229dae21e10e201d971f04691e04cd1d920a1c06651b135e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4920c93ac1a637a13d4920e13ac1a548a0ee34978f333e8a3333fc31be9037a14137a13f3c9e7647e363349793333e8c46f36f3333fa31be9337a13c37a13a4518c93aa1463aa1473f91e03f9eb73aa1443aa1433aa1453aa1403aa13f3aa1413aa1423aa13e3aa13d3f91e44411fa429e783f91df439e74429e77439e73429e76429e75418e9c409134349785333e91319e5131b3fb31be883b17713f91e33f91e13f9eba3f9eb83e630234978d333e8e3d713231b3fd31be8e349787333e9031b3fc31be8a37a14537a14337bacb37bac93c9e7737c1a63b20ee3aa13b3aa13a3aa13c3aa13939867238e4d534978b333e9332f36f31b3fa31be8c37bac837bac637c1a53686fa3497a73545bd349791333e9232f36c31be9230816e2f8126),
      (9, 0x3abaca3abac93abacb37a13e3c9e753abac73abac63abac837a139)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x4b178737a140519e735599144b178b5464d537a13b5386724b17903f91e23f9eb952190c4b178d0263024b178f37a14437baca519e744ea0c95019144b17934f636337bac74ea0e12a120b4b179128c5bd4d06fa4c862c2a120c4b17a74a062c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x73bab6633a38631172690d66633a3363116e63115a721f76633a8d64b1c1631164631183690d67633a8664b1c263116063117f3aa159631178690d723aa1586311743aa157631176690d6e710efa700d8d6f0f0f6e114c16353a6d24ae6cbab36a918d63116a6311896b39a66b114d690d73690d11633a9864b1bf631166631185633aa964b1be631168631187690d69690d6f690d0e3aa1523aa1513987006351e664bd8d633ab564b1bd6a916c63118f690d6b3aa1543aa1533aa1553aa15668065914b51e6796a466e0ab65682464b1c364bd8f6351da64bd8e633a7a62009961610e5d9d97608bc15f73a05e62395d9d985c0bc35b82df5a80bd2e2a7f2b4f582de84a29a7a0274aaa272707598d7a598d7b588ceb57809b5686651b0794),
      (48, 0x73b97a73911d750c6c73b99f7391421787b016353973914f750cd273b98f73912f73b9a8739150750c6f750cca6351cc73b9aa739154750cc82e1a7a73d1cb77637229c9be6339ab6311567812ae73d1d81dc5b32e1a7b73d1e5776373768aaa29caea73ba83598d20598d23598d27598d21598d22598d24750c0d750c0b73d1cd6339a9598cfe63115274468073d1e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 9 318 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x940c1e228c57940bd0228d56228cf6228d5b930d8e9205d49105b3439e72908d8e8f85d48e0df08db8eb8caaf88caaf98caaf58caafa8caafb8caaf68caafc8caaf78b9fa08b9fa18b9f9e8b9fa28b9f9f824a7b82503f86b42686b436882a2b8af4f189d3e9883c177ee28f86bea887f4f386beae7c612286be9f85628983982f84e4aa83983482472a81ee8080c6047f12b37ee2927d64b27c61217b19737a98dd79935e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 2, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0794
