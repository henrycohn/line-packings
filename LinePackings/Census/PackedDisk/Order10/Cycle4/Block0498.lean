module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0498

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19920 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19921 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19922 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x8232a506bd3035004309528a5ed01aa8100909b96d3c30e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19923 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 1 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x75150203089)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19924 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (8, 0x3004474e295b64e788c07224b2b6314a840311d38356901aa0208ca9452f689d001048649e78ae5fb0044322135b5f2740023111093dab139e20110674dab88bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19925 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x1188c8c9e95c0d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19926 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xce1020b934a90a5402184c8cd69789cf1208053e513b45fb2882049f069d3bc4c480121372da797ec0208ca941af4c9cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19927 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (6, 0xc40099193d2b93a02718105cd256c543100ce449516942a1984023a706ad2274046011d38a56d81a82200c8849ed580d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19928 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 4 6 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x82322135b5f035404309919ad2f01a824100a7ca276830e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19929 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19930 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19931 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19932 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19933 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19934 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19935 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19936 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 1, 0, 1, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x8233148849f0350043090a6464f01aa81008a819d36c30e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19937 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1, 0, 0, 0, 3, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19938 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19939 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (8, 0x100864299193c4e810023290e9c1b274002311cc54a2981aa011888732335c9cf100883314f9465fb00c22390a941a273cc20390464d510a5422010c3426e58bf6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19940 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (1, 0x3088c72213580d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19941 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 3 w = true :=
  ⟨unpackHints 4 14 65 [
      (2, 0x1da91ac80e11c00006961d440308c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19942 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (12, 0x886521d38364e40082519927c532be004128cc93e29960e01188e42a50689cc009048199272e5f6900e6184a8a2475948c5024e3412336f6030888732335da2e01046531d38a4d17118e04d42444f759404128cc93e29857c000886629f14f115)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19943 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackHints 4 14 65 [
      (9, 0xf4c47361d44007c31180c221cb84e04a8806231c884d603494020992441e7b580220146449f069ac8008c4731528a6122080643a0a934a142c0231192541e98116220106741b358234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19944 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 14 w = true :=
  ⟨unpackHints 4 14 65 [
      (5, 0x208c85323278a8b8bd239b0ea2003ea80823214c8c9e09100048dec3a8806138020906629f28c22d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19945 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19946 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (13, 0x110ca441b27d4a5010cc12a698bcd4d8086609534c5e6a7c023120853e4d187a0120903326e5cc3c201cc30951448eb3118a049c682466ddc8c5024e3412336f0402982339309db84231c09a84889ee9b81c061a091acbcbfc04130ce8a66bb574000886731315f30e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19947 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19948 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackHints 4 14 65 [
      (58, 0x1c66400241553ad70402982339309cfbe2014c119c984e7e10044329106c9fa8748053046726139688402982339309cb490104c549c989c5f0080a311d06cd2a87c022191072e6d97e402098a9393138be60104c549c989c5ee18101118a7cd3aeb4022191072e6d94de02098a9393138be22020a1198974e4a389005424c3bca4db04802a1261de526e8402982339309c2f00104a649e78a65eb80825324f3c532f68041299279e2997a002094c93cf14cbd3231c09a84889ee990806411506c9fbc1004609c644a0b54a06011c2441726da9e3008e1220b936d1db8cc800482aa75a348c7026a12227ba6a6009c46417349a48011c26291289f5288806411506c9f26e840220ce8366b13800010c2439706f472008c44414f9b44d00804419d06cd629e8045018e3412366660008c4639714b3140198e0090554794f004a400cf2b62c9400e019904156365fa813a00228ec9c3a5231c09a84889ee86100c509113be60b61424480461dd1c0e8a12180238f09e5d72018a122277cc17291d00314244cf91d5420311271e255a1c403142444ef98b3301844839899af1e2100c509113be62cf0068104a6266f47da813a00228ec9c7d0409d00114764e3e000c223a4c4c576821027400451d938f84012886839336eb6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19949 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19950 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 4 15 w = true :=
  ⟨unpackHints 4 14 65 [
      (44, 0x1046531c99c4a6ba04a800cf2b664a6df248e2c3a8800f66402982339309cfbb2014c119c984e59f808232a4c4c5e28662f48e6c3a8800f9a402a023312e9c1112014c119c984e174c5e91cd8751001f3d3158e6e3b080526ef8a47361d44007d17cda78a46b202b343e291cd8751001f48066380241551e53207a47161d440317a03da78a46b2039450004508cc4ba3c3d0c01208c72e71344402284c71a1349e3a7c5239b0ea2003e5be291cd8751001f4c0201950415afe5f807a47161d440317b00046229898bd884a8488008c3ba781b5f148e6c3a8800f98f934f148d640566a7c5239b0ea2003e700823298e4ce20de5027400451d938f9498ac7371d840293950804449878bd14f3e291cd8751001ed1f148e6c3a8800f94f8a47361d44007d001046549898bc0ccb9868008b1a665aea2f48e6c3a8800fae40398612a2891d677c5a79a46b202b3980024008a3b1fc25404128ce62633b40000246f61d440309d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19951 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19952 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackHints 4 14 65 [
      (35, 0x1a4c700482aa359e05252006795b140d6051182339309c2df3004e84d89596a40380434a086ac6a7084602152695f1c78403098454d317827811810449656be29198027426c4acb5204c013a1362565a906a01052821af3d9fb11808549a57c71d208c08224b2b5f1488c013a1362565a908220148944ef69e47500829410d79ed0031c69808b1a625a1d402099243e27d6eaa0104c921f13e39b03a043095343524700462398a8cd317284032912645e547cca20242444ef69b870100a122277b591b0080509113bdaccd5402099243e27d6d401188c929f14c222100ca449917951ee9152031c682466de5402099243e27c70b27c5aa120c022ec10094623a0d9a51ee800412a086bcfcc38403221253da50a9e01188c929f14c502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19953 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 6 62 w = true :=
  ⟨unpackHints 4 14 65 [
      (25, 0xa2020243ced981127a6239b0ea2003df3d311cd8751001ec0c2021d069573292c0309845452f980967a6239b0ea2003e080c2611514be60251e988e6c3a8800f78f4c47361d44007ae5100c122277cc7d9bd311cd8751001eed440304889df31f74a20182444ef99b7c7a6239b0ea2003dfbd311cd8751001ef5ed91e291ac80acd8f4c47361d44007b17a6239b0ea2003d780805090f3b62c3cc040284879db161ea20188e821b358199100865410d9bed043d311cd8751001f09e988e6c3a8800f802010c8839736c222)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19954 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19955 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19956 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 3 7 w = true :=
  ⟨unpackHints 4 14 65 [
      (13, 0x2020ca23a6c89488010cc12a698bce3e0086609534c5e72000231208549ed17c20120903324e5cbd4201cc30951448e9b900a608ce4c276ddc8c5024e341233708402982339309db78231c09a84889eeb301807113058cecbfc04130ce9452bb8ae02280c71a091b337)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19957 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19958 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackHints 4 14 65 [
      (34, 0x1869b80241551acd88141c0334ab987af40a0e019a55cc3d8918054a2879c76df10283806695730f7a8141c0334ab987bf10106231cb9c460380443220e9adb2b890283806695730f9c463813509113dd64619d3011634c5751008c138c89416a92c8e8018a12267c91c20114644a2f6a39b1008a322517b55bab8cc800482aa759cc8c7026a12227bace600a04749ab4abae011c26291289f52a8806411526be3437c40220d093dab21d202014c8a1e71f3340004623a0d5a5a1a00805322879c7ccd40231112545ed15c4201106849ed59199100883424f6ac2e9808a031c68246ccd8003088c53e29e8a202014c8a1e71f3376004a23a513a7687020e2184a9a1a91d4001288c83ce9e848c0094474a274ed0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19959 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 3, 4, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0498
