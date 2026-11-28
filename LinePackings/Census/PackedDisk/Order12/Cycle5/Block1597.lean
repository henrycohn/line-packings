module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1597

private def images : List Nat := [
  0x81804bbaaa64d2312ad3010d14b1d5919d6101156115181804b3aaa64d237008a30a16a224db980483aaa64d238b0809d92233aaba8804822ec549e78a880bd1e61224d8a880b51e61224d13ad3018898b154028808d1e61224d00804822ac549e712257010cfa2991a2880bc9e61220d95102b29e601191b2880a49e61220d02880a49e61220d32040952ec22a2f9b2b7010477a910055849de2853ce3051849de2853ce39008a11911a31d604984bd62853ce3038c29daaa441a5038c2a5a6a441a5a19d60088d82152bb255010477a9103204084aec22a8f1100692aee652293100262a9044aef110065329075a69b19d40088d8215204102ada6c3396504102b526c3396502046a49b782caf1100653277755310308eaa67758cf11180483af36552b3004861297929f1838c0ada6a23123100ce51275b31317a297128079b090a9a1610149711920308a9da28a3ce31180483ab664d2b6caf5340034b88a30804822f4549ed9b297010477a910909100188bab9966891430213511d633ab7010498b1527a040bcaac34165451f7128079b09095db5340034b88aa49b7340034b88a94523a59855b8c04095230214611d67008a30a17921b591a1610149711947d1b7348034c08a100ce512c99b23490914301d151196008d4521858da6e12a97010c99b1d04095430213611d6122160188b9b99422a56008cd821d401a17121457ca8c1008c81a49bb9743008c40a51a29f701196129077d250019d40088d8215203275010477a91001a141014971192100cc41251a29f700912301d15119401152120cdac1d6008ce22153b41b50008c11911a397312a93010d14b1d66c0c0ada6a23923ab277010477a91071a160088d921549b8c0bd22a231239b8c0b522a23123732b7010478a912ab8c09da2a23123100cc41293b2a2f00914301d15119312216010cf92994008d022155b49af00912301d4511919c2d5120077a88caa257128078b08e6891630213511d55008c11913b3a15999d60088d8215484ab7120077a88c61002a2ad0449e761002a2af0449e76a040952ee22a279900262ad0451e730048611d1a2ad341a16101537119484ad5120077a88c30048612cf92a916008a30a0fa22571180483a4965aab118044424b75aad82040acaec229e71100642a51652ef100cc41251b2a8f11804732d2552290204084aac229e71008a71ad2a322980912301d451196838c0b526a23123819d610113611540008a11911a31d330804722d2542ad100ce51290b326982040b4aac229e76008a309d79221580914301d6511931180443a1465a6b42840952ee2322782040952ec229e7,
  0x13ab7018898b15233ad50088d821524080484aec551e733ab6101116115201154309cd9221640804a59f3544ed40804951f6544ed33a760088d8215465677010477a91012254301d1511960119411911b397351002bcaae441a70115211911a31d60115411911b31d3122162015571993122562018b819d40115440a13619d60115640a13619d50115240a14619d61221620153719940115440a16619d3051447de2664d2304944adde6645233100292aee442ad130c09da2822a8f130c0b522822a4fa99d60088d82152a008a30a0f921b7a008c11911b397301848849b6a3cab11804942ec7552b30048612d2a29f133ad3010498b154452f1128079b08e4095430216611d312ad3010c9ab1d04095630213611d5122150188b9b99661006b3a688556301a4f121458d2cc01848742aa95da50008a30a0fa224d100ce51113b32911008c41a14b3a6b30048612d092a8f71002b3268552276008a309d492217118044424c75aab95142b3226011c90094c3224eb522571a170088d9215471a570088da2151a59027aa2601193ab2d1010477a912b28808d1e61224d628809da261228f999d70088d821544b0809da2612a8f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3a3d603a3d72ed2062d2a172cac872bc5362ac5380927dc2bc5352bc5342ac53729400e28c54e28c54d270cbf2681ea2586e7248bce2381841f8dcf041fc41e96e4142b711e96ea2298d721e4a8142b8620c2d71f8db0041fd01ea0e21ca4fe1a3b070927851ba4f31a3afc092d841d9aac1ba4f41a3af71a3b0b1ba4ea1a3ae61ca4fd1a3b030927811ba4eb1a3aed19a90d19a90c19a90b189c8004145f17691c09279b0ba09015944c04145112e87213aace169aab15945a141c7a13a64c12e9180513c90017480017470513cb0513ca0017491113d81113d71113d6100b050f0a6d0e88d70d00f10c8b080414860ba0910ac73b03a9350ac73c09279a08804b0519060712010645fd05190504149104142f03a93302c5d80164ba0019f3),
      (96, 0x4f196555f23a142b8f20c2dd041fd61ea0cb1e93451e93474f19584f19575467b153ca9a52cf1c5156da0019ec41af5241af515014304f26d411190a2cac9e2cac9d0019f44e1fe91e967d4dc2374c63931767c20927d44bf6141767652cacf12936f44af1db3eede33eeb264958a74860492fca8017674c0927d347f5c446e68f45224e45224b4522492c9ab12d1a70446dc143617b2d2a162cac88424f310ba4dc1768882cacf342340c424f5a41b59840e24c3eeec23fc6d43ee85c0927db3d46353c75943bd40f3aaaa739686738507d3780d23601393504c53407fa3381be3206d53186753081702ed2b92ed2ba0927d62ed2bf2ed2c02cacf02936f52ed2e02ed2e12ed2dd2ed2cd2ed2d12fca812ed2ab0927d52ed2ad2ed2af03a3d8),
      (24, 0x1e93444f19565cbe2d5b29fd1e96b44f19645a6cf6142b79041fc82c9abc4f195459ba7252b29758a0842caca220c2ef1ea0ca57c8895626652caca11a3b1f1ba4ce2caca91e96b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (32, 0x1e93464f19556d23331e93021e93016c1a716c1a726b9a725467b341af536a995541a3336985f36898d50b9f1a6592dd6713026713016713466613116593116418d5631f1a6205f31f8df561940f600df55f92dc5e92e25e92e35e92e75d92de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9279794465193680492e1280f0a39910f099002bb0c8ae88f4e4603a9368967530927998ec64d8d926e0645ff8ce4d48b14c78b14b903a9348ad3b28967cb88612682bf0581a0ce85383456265c70291780e5378436b887acba8436b286b95482bf1f81a0d0853835839c4f8436b5839c817029186f94ae82bf3381a0e480e3f880e3fa09278380e48680e48b092d8280e56d80e5712fca82794b2709277f794cfd794cf77fcd997eca8d794b477d36f07ccd24794d257b2fa57b2fa47b2fa77acda97acda8794b4d78149478149378149f779c18769c8f769c8d779c16779c14769c8b750b720f0a2474815e0c88d07300f970291270291170291309279872898971942271948971940c7029157194217194887029147029166f94ab6e8103),
      (62, 0x8b149b142b3d8b1fdb853a0153aa529aaeac87acb4142b3a8b1fd8912d318d944a8b1449702f8c142b4c8b1fe19bc4985620bb87acb720c2f081a0cf9c5dfc56266087acb695ea438436b987acbb142b5c20c2de8b1ff081a0d19bdddd95eafa95eac9142f159aa89d8436b78436b687acb587acb387acb0142b5220c2d88b1fe881a0e599641b1767be09278493680a176760092d8398e5ba95ed5a2fca8317674809278093688a97e69d03afbf03afbd03afbe96c73895e8f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x9f92e2a4197aa3123ba29207631271a18664a085fa9f92e39e22589d9e81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0xb892e1b0a2adaf9e7fac8615b892e0839d0071951e839d29719596b715e3ac8614b62076b29349b51560b292ffb11a73b41de0b31bf1b31bf0b29300b11a7428c59cb0a292af9e8205120eae921111121511121d05121aad8633ac8616a88a5ba6076aa58787a88a5aa60769a58785ab09aca608b3aa2d11aa0edfa987e4a78686a8884fa586baa98b0ba88a59a78741a786c7a60746a6076ba58786)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 5, 4, 1, 0, 3, 1] 9 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xb9064e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 5, 4, 1, 0, 3, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 3, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 1, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 5, 4, 1, 0, 3, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 5, 4, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 5, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 5, 4, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 5, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 5, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 5, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1597
