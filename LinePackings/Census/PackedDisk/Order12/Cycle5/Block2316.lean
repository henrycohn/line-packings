module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2316

private def images : List Nat := [
  0x48ef0aadc56c8c0202ef55228934e3755428100cb20d2b4d427100ca20d0ab9428100cb20d20128f1225689dab001d511a0c9a56504d427100ca20d00028f22a28934e30028f1224a89da558eaeba6079b080012d11228a99ded202d563a6682d23202d35322675523039428100ca20d2002932322672d232014c92054b38d02018a8184eb5112001427100c920d0b0806ac10a231d3b8806ac10a231d3b8046928904399490806bc10a231d5b0046928904399400806ac10a231d3a8804bc10e33152b0804ac10e331520088ab38d04499400804ac10e3315201046bc9504399412004ada0e3315215912742a0229a7a0184718579291013016819c822a939818471856a29107018481856a2912b01847185492910001847185492910a199175a60229239021722a82435e775606610179204a81aae10092bad89530488da8401a4f81af22004eaad0d40a92200cab3e0d83a4661017a204a302125090475e8d010469d9cc5221550acc91808a389001046aba0c5225700886bca08531d52280c8d2c8119d3201cc40946856d371aac10090ba5537199385aa022923010d0abaca1224d509969228023a27010d2742ca1228d819d544ae02316320154732c244a275099444ae023a27010d063aca122556394281016a20d26514271017920d01011271a04552ed010ce9d98a12215010d0ab1ca12257010ce9b2ca12215052ef22a28934e333aac10090ba553728489b2c401a91628488da8401a4f03af52326682d2381993bbaa0229238095692280231e771991ada602292333a6c10096aa551709109daa0229a703ab711a0c9a565b28487d24401a0d4095684a80231e74095484ae0231e78091275aa0229a7b091075260229a705e44618558290e0095482240231e71228a30092bbd913008e942c2532a933ab0200569ad0d12250200d4bb5cb5524261017820ce920506d6c4019cba28487de4401a0d75a06610159204a100d0a224463aeb3008ea4a02532e9009146114684acf032847185692910928487d2c401a0d0398481856a291291a142004ebad0d920506da84019cb428527d2c401a0d920506d2c4019cb028487d24401a0d0090ab388695191b100c8aa88119d31228a81812b308ea28488b2c401a4f0398491850b2914628489bac401a910118e408cab4e15018449d9d042994a20527aac401a0d008c4bd1488399301844ac1d2429965100c8d2c8119d36100e9aac811a15b28488b28401a4f0008e91a02532a9b199383aa022923a095682240231e7a099642a4023a272500c8aac8119d371995942e022923502967118244a270404a71192322977027511a04626eb,
  0x104ab41c6451930104ab398644a912018ea204ab40d2658049ba86121514504a7cac60119173004ac2c612153950486c2c60114f01046bd18a441d3000c29b08e821542028a7184cb491001046b31ca44a1563804ac2c6121530204a7ca8601191030049ba8612151201547184cb4910038804d60c508d22018e408cab4e1520046b31ca44a15000049b986121510004a7a2460119112006bca0a231d512004bc24e3315401048a314e34257a9802bba0c22912a808a8184e65912b88069290c23a15b88069220a231d5b1802aba0c229128008a9184e65914a08069290c23a17a08069220a231d712a887100cb48d00114c92054b38d0100c86114e84a970118692854b3910008cc92090759541008a8190e6525701802aba0c229120008a8184e65112008069290c23a15008069220a231d503ad511a0c9a565b9804ac1c812993b88049215033994052ef1224a89da591804bc1c81299590804a215033996052d32322672d23122926100ab40ce658804cdd4508d0008cea28924419601048a30d2541d6038c29b0968215402846a3092441d60088c820d2551d6030804cdd4508d00080492150339940121711a4eaa56d011d511a0c9a6eb58ef2ab6057a0c0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x41c6b07a1de041c6806297c041c6a056756041c6900c85403c21e02bd6301f35f00c856)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x248bc827a469248bca23d043262e7025458d248bc923d04222e3ec219c790b0c580b0c5a20dcfd0b0c551fa934188c5e1dcfb7188c61188c5f1e07331dcfb81c0ee6188c621bb8e91a8d5f19d12119d17519d12b188c601783d80b0d5c0b0d5e16c02e0b0d3c13df200b0d4609df900a114313df280a11460b0d570b0d010a1149150c4514d9e513df271211490b0d590b0d0b0a114b09df9411e29010cd7e0fc9490e915e0cd1290e917d0b0d520d3c110cd9950b0d540b0cee0a114809df93088451)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x29aeea28d99b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x30d02633215e30d02530d02423cff623cff731b434319e633b9c343b9d943a345039e28f38df4238df7b371da038df5d37324828d4b728df163698d030d03e354e253491e433215f32073c31beac30d03d30d03c23d006248c1727a46a248c192f4f4e26313225458e248c182e4d312e4e902e4cba2d075a2d0ac72c073a2b059d23d00729a8a7188d4a1dcfcc188d4d188d4b1e07371dcfcd1c0ee8188d4e19d12819d17d064b50188d4c2a03ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x4a344d03beca49bad14853db475ade46612045f0fe448f4c4352c44253d64173894067bb3d53e43c45ff3f4e833e46063d53eb3c4601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 9 510 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x4c1af34a345103b47503b47303b47449a1df49a1dc49a1dd4c1af845eb2019b75645eb2145eb224c1af4566dd219b74245eddc45eddd2e30e02e31e144ad6219b6d457e3f243676a4c1aeb566b1419b71b55ef6d55ef3519b69822e3ed4067c14c1b3d4c1b3654aaf44c1b3f4c1b3a536cc34c1b344c1b0a52ef4419b71051eccc3f312d4c1dbb4c1dad5069174c1dbd4c1db05064034c1da34c1d9c4ff3864c1da54c1d9f4e72094d9d6a4c1d9a4c1d6e4b6ccf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 9 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x41bff599eb3589f1b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x5c0c3b5f07145c0c3a5c0c3c6006ca5f07165c0c3d5f07155e8c085d0abd5c0c405b071c5c0c3e5d0ace5d0abc5d07605c0c415c0c3f5b071d5b07175a005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x6212506118df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x62122761130c6c92066b920a6b92076a120769920c6812066780cb65133766135e66136166134065133d65133c6488ae6300d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x82918a7fb9a6818d757e9c6d80def480deea7f914d7e8ceb7d613f7c54897b628a7b626b7a0d7879816b78046977814476016a7561407310b675613f720b7674117c7331bc72177171046f70011a6f9dbb6f8d5c6e0d536e1d996d0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0xa79458a79912a6149ca5a744929d79929d7b929d7d929d7a9d9a7da44c06a33426a34f6fa2e367a199883b9b1f3b9b1b3b9b223b9b20a199838f1d608f1d638f1d5d8f1d5ba19987a04aea9f3a839f51e59ee3739d9a7b8c16978c16988c169a8c16998c169b9c5f209b8d3c9ad4cc99f5c1980a979750579603b49502cf9503d294848d93813d929d77929d7391ca7b903bea3b9b1c3b9b218f1d648f1d5e8ecbc28d3c178c16958c16968b115e8a4a618946b88875bb87cae7121144863be785c6ae8403a983032d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0xbbdf9fb9b9a2bad057bad05c6f9ca16f9da3b75f27b759e5b69149b991496f8d016f8d57b88c45b75f28b759e9b69143b5117db09147b0914ab4494cb09144ac0452b383b46e0d54b09148b20aebb0914bb159956e31f66e1d9ab09146af045cae80aead17a4ac045195033babcdbf6e4e9caa5129a98002a80031)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2316
