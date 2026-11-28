module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0694

private def images : List Nat := [
  0x48ef0aadcd91804202ef5523269c69755428101641a4db4d427101441a0dab9428101641a4d0128f122513b577001d511a134acad04d427101441a0d0028f22a3269c690028f122513b4ab58eaeba61361006012d1122933bdab202d563a705a467202d35322eaa467039428101441a4d002932322e5a4672014c9205671a152018a81856a224f001427101241a0db0806ac10463a6bb8806ac10463a6bb8046928887329190806bc10463aabb0046928887329100806ac10463a6ba8804bc10662a4fb0804ac10662a4f0088ab38c89329100804ac10662a4f01046bc9487329112004ada0662a4f1dd337c6855b0c0a0184718525221613016819c455269981847185452217701848185452257b01847185252215001847185252215a9db07de455a0409021722a886bce375606610124095681aae100975b133530488da80349e581af2200555a1af40a92200d67c1ab83a466101440956302125090ebd1a5010469d9ca442ad50acc918147120901046aba0a44aed00886bca0a63aa92280c8d2c233a69201cc40950ada6771aac100974aa7179db28de855a040010d0abac2449ab58db79a6a57c0c0010d2742c2451ab89df44cec56a84020154732c8944e358db54cec57c0c0010d063ac244aab639428101441a57651427101241a161011271a0aa5da5010ce9d982442ab010d0ab1c244aeb010ce9b2c2442ab052ef22a3269c6933aac100974aa71728489b2c035225628488da80349e503af5232705a46789db2b3e855a04088d779a6a56b8c079db0a5e455a04033a6c100954aa3778d3195e855b0c003ab711a134acadb28487d240341a548d778cea56b8c088d337de855b0c0b8d317d6455b0c005e4461850521d448d758cec56b8c000d758a6656b8c01228a300977b2333008e942ca6552333ab0200535a1b712250200d76b9755524261010419d6920506d6c033965a28487de40341a575a066101240954100d0a224c75d653008ea4a0a65d230091461150959e7032847185252217928487d2c0341a503984818545225791a14200575a1af920506da8033965428527d2c0341a5920506d2c033965028487d240341a50090ab3892a3227b100c8aa8233a691228a81816611d3a28488b2c0349e5039849185652291628489bac0352250118e408d69c2ab018449d9c853291a20527aac0341a5008c4bd1507326901844ac1c8532d35100c8d2c233a696100e9aac2342a9b28488b280349e50008e91a0a65523b9db28be855a040a8d778a6656b8c0a8db74ae657c0c02500c8aac233a6979db49c6c55a0405029671188944e30404a71186452f37027511a0c4dd65,
  0x12006bca0463aab12004bc24662a8f01048a314684aefa9802bba045224da808a8184cb224fb880692904742adb88069220463aabb1802aba045224d8008a9184cb228fa080692904742eda08069220463aeb12a887101691a0d0114c9205671a15100c861150952ef011869285672215008cc9208eb2a911008a8190ca4aef01802aba045224d0008a8184ca224f0080692904742ad008069220463aab03ad511a134acadb9804ac1c253269b88049214673291052ef122513b4ab91804bc1c2532a990804a2146732d1052d32322e5a4671229261016819cb658804cdca11a15008cea2888832d301048a30ca83ad3038c29b09042a9702846a308883ad30088c820caa3ad3030804cdca11a150080492146732910121711a554adaf011d511a134dd6d58ef2ab60f41804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x41c6b0721de041c6806a97c041c6a05e756041c6900c85403421e02bd6301f35f00c856)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x248bc827a469248bca23d043262e7025458d248bc923d04222e3ec219c790b0c580b0c5a20dcfd0b0c551fa934188c5e1dcfb7188c61188c5f1e07331dcfb81c0ee6188c621bb8e91a8d5f19d12119d17519d12b188c601783d80b0d5c0b0d5e16c02e0b0d3c13df200b0d4609df900a114313df280a11460b0d570b0d010a1149150c4514d9e513df271211490b0d590b0d0b0a114b09df9411e29010cd7e0fc9490e915e0cd1290e917d0b0d520d3c110cd9950b0d540b0cee0a114809df93088451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x29aeea28d99b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x30d02633215e30d02530d02423cff623cff731b434319e633b9c343b9d943a345039e28f38df4238df7b371da038df5d37324828d4b728df163618d030d03e35ce253411e433215f32873c31beac30d03d30d03c23d006248c1727a46a248c192fcf4e26313225458e248c182bcd312bce902bccba2e875a2e8ac72d873a2c059d2bd00729a8a7188d4a1dcfcc188d4d188d4b1e07371dcfcd1c0ee8188d4e19d12819d17d06cb50188d4c2a83ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x4a344d033eca493ad14853db47dade4661204570fe448f4c43d2c44253d64173894067bb3d53e43c45ff3f4e833e46063d53eb3c4601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 9 510 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x4c1af34a34510334750334730334744921df4921dc4921dd4c1af8456b2019b756456b21456b224c1af4566dd219b742456ddc456ddd2bb0e02bb1e144ad6219b6d457e3f243e76a4c1aeb566b1419b71b55ef6d55ef3519b69822e3ed4067c14c1b3d4c1b3654aaf44c1b3f4c1b3a536cc34c1b344c1b0a52ef4419b71051eccc3f312d4c1dbb4c1dad5069174c1dbd4c1db05064034c1da34c1d9c4ff3864c1da54c1d9f4e72094d9d6a4c1d9a4c1d6e4b6ccf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x41bff591eb3589f1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x5c0c3b5f07145c0c3a5c0c3c6086ca5f07165c0c3d5f07155e8c085d0abd5c0c405b071c5c0c3e5d0ace5d0abc5d07605c0c415c0c3f5b071d5b07175a005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x6212506118df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x62122761130c6c92066b920a6b92076a120769920c6812066780cb65133766135e66136166134065133d65133c6488ae6300d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x82918a7fb9a6818d757e9c6d80def480deea7f914d7e8ceb7d613f7c54897b628a7b626b7a0d7879816b78046977814476016a7561407310b675613f720b7674117c7331bc72177171046f70011a6f9dbb6f8d5c6e0d536e1d996d0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0xa79458a79912a6149ca5a744929d79929d7b929d7d929d7a9d9a7da44c06a33426a34f6fa2e367a199883b9b1f3b9b1b3b9b223b9b20a199838f1d608f1d638f1d5d8f1d5ba19987a04aea9f3a839f51e59ee3739d9a7b8c16978c16988c169a8c16998c169b9c5f209b8d3c9ad4cc99f5c1980a979750579603b49502cf9503d294848d93813d929d77929d7391ca7b903bea3b9b1c3b9b218f1d648f1d5e8ecbc28d3c178c16958c16968b115e8a4a618946b88875bb87cae7121144863be785c6ae8403a983032d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0694
