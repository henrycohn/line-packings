module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1368

private def images : List Nat := [
  0x9c40ca5c833bd481224401af15b1f50128811a377b173a450d9d8455b8c033aa81021661152122ea2029071993012f240aac71a0b012b040aca619d3122ea20250719943424400af55a1af9a40eadc833c58a7c094bc80d5a04650a6c202c8819d5012ae30aea9220d88aac202e8919cba01b240ae471a0bb0a6c202a8819cb00a6c202a8819cb8c8967d00d5a046bc48fac8095b0c20126c30aca821d5abc90b48095b0c271a4400ab05a1b781ae81024e611547d492bc00d5a04661a4400ace5a2157d492b400d5a0464d4919d80b6b8c212ac6012347b13333242012f14a9f505a42341b54acaf04282349b74acaf8240ebd4833cd8a159c0232b13cd2b05a42451b13bcab33282012f34aa2fba40eacc833c58a61a8400af05a24f12286012f26a9f112ac6012747b229142c401ab26b969aa40eb4c833c58a01aa81024e611510240eacc833c58a12286012f06aa4f33242012f14aa8fa81b030ae45224f80aae302c851193a8a6e302c85119100a6e30288511918dc947c80d5a0467c492bd0095b0c212246012b06a9f78cc8fbd0095b0c20448fac8095b0c212246012ce6aa151224401aee5b235012e811a6c8b975011c2332b14cd778bc94bcc095b0c29c48fbd4095b0c2abc92bc4095b0c293c94bc4095b0c27c494bcc095b0c2102e8229f49c4ed03c92ac4095b0c220266122ea7c1b5b4092abc095b0c27d492bc4095b0c2ac092bbc095b0c220226122ea6ba931228401aee5b271012e811aae9c16d1224401aee5b29133a02012cc4aa5512a2401ae86bab350ac401a706baa9012c6122b27c1ab00a8401a706b969012c6122706baab8a493adc0b6b8c281a42012ec4aa8f80ae6012aa7b2691218022acf3c675bd40e9a4833c58a01a42012ac4aa2f00aa60126a7b2291218022a8f3c6f300a84449f05dda703c92ac00d5a04633a42012ec4aa359a491bd40b6b8c2149c0342ed2ad358a4969d40b6b8c204ec46263558cef05a846263358cef129c0232b13cd374c493bd00f6a846012a6122ea8c9ed012e811aac8ba6b024919d40b6b8c201266122aa7c2edabc92b400d5a0468bc94bc80d5a046adc0e9a4833c58abc00eaa4833cd8ab44934d40b6b8c20120244aef3b57500242341b54acaf044934d40b6b8c2002846263358cef009c0232b13cd2b121c0232f13ceab85c0eaa4833cd8a01242342f54adafb540e9a4833c58a01242452f13bdab0120233af34d56d0540e9a4833c58a01050bd4cb4cdcc000914cc0b6b8c201050add0d3be4a8cc967d00d5a046b44947c80d5a0460120233af34aead9c4967d00d5a046044947c80d5a0462020244aaf3b6eb,
  0x500919d8556b8c81100eb4d493c594008d3adc8d7c10a008d19d8956b90a1100ca5d113bd5233aa810256611516cd0fad8455c0c050a2c202d2419d54cc0eadc833c58aadc914cc0b6b8c24dc919d40b6b8c2012b030aec5224f05e42341b54acaf8dc934d40b6b8c2054914cc0b6b8c29c40cadc833bd480126e30af45220d0122c30a92521d61228401af35b22fbc40c954833bd48012c811a747b22b1224401af15b28f012f040a74619cb122aa202567199174c0ca5c833c54812246012f56a9f10440c954833bd4812246012f56aa0f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 0, 4, 7, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0xd90770db0d20a8baa141c9c16514716514617498b17498a16514516514415cb450c4957140cfb1383341283c811037210830e0e51490e51480c49870c49860fb76c0e514a0dbd040c498809039f0b11300b39900a97a609039e09039d081711069afb080b2507802e068c47038abd051aa4051aa3051aa1051aa2051aa0051a95051a94051a930418cc02195303967f02195001012e000c37)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x332a2e3209173102381818ab288c1f3005bf18185e22c9f12fcbb82e247a22c9f42b4a132e214d22c9f02fcbb72e246e22c9f322c9f22b4a122db2af2db2ae2db2b02b4a742daa9b2b4a722e214e2b4a732daa9c2b4a7122c6e622c6e722d00422d0812b4a0d2b4a0c2c8c6e22d0031fb8c02b4a0b2343962b4a0a2a01a10903aa0903ab2982481812db1812da1812d91812c61812c51818af1818ac1818ad1818ae288bd1278c0e2600c522cb11253aba22cbfa25211222cb1022cbf922cb0f24d17c24d12724d17d24d12823441b23441a22ce8822ccb221481a20474e1fb8911fb8691e64001e64a31e64a41e63781e63791e64271e64281d0ef31d2d1d1c94951b83d31b83c31812c71818b21818b01818b11a0d891911af18185f181860),
      (33, 0x3807a737ad17378ee81c892a360671351e7b351e6d3214871911f024c5f734459024c6b924d05a24d05924cfcd24cfcc24c98524c9841911f11911b01911b122cb43253ab722cb44334b202b4b4f2b4b5023441f3328a83328613328f6332a5a2b4b8c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x4286fd47066e4687374286fe42870145864f448ab4448ab1448ab3448ab2448ab0448aaf438d47438d49438d48438d4c438d4e438d4d438d4b438d4a41870a428702408c1b408c1c418709408c1a3f0c003e805a3d07383c859e3b862d3a859d39059e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x564d305b4f4d564d315b4f4e69a10968246a58cb1f64cb41682468564d2364cd2264cd236711b36711b46511b250b14850b13150b13250b13e6711b5669e79669e9b6511f264ce8650aa5b64ce876211c522cbcf5a9866564e4a63c58e234429621ea561bce360c1415aa1525aa1495aa1bc5f51cc5f51e62147dc2147db5eb7545d41715aa14b5c187b5c21c25b4f2d5b4f705a986c5aa1ab564e8f564cb9564e90564cba5987a358cbd458aa2d564e87572a5b564e8655019e5403c35403d31818b35385ab5211dd18186118186218186418186350b726513d8d513d014fa73e513d0050b7274fa7284e82384d18b44c87054c87064c87034a8c154a8c164a8c184a8c194a8c174c87044c87004c87074c86ff4b866b4a8aad49805948858b),
      (3, 0x5c187764c7306691bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x7b1e687214957a07a379ad1d798ef378891777066d64cb4276a468564b41734b1f7549847549857411e557313e5c21e37328607328a77328f57411e6734bd4732a2d72092a70bd0d7137917137906f27dd71379a70bd936f27e56e02486d18d14c87086c86fc6b05be4a8aae6a859c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 4, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0x8905ad88073988073a8785be86058e8406fc84066b85873884070b830c1f7f075e7f075d7f075c7f07597f075a7f075b830c1e7f075f830c1d7f0acd7f0acc7f0ac97f0acb7f0aca7f0ac87f0ac67f0ac782866d7f0aae7f0aad8100597f0ab9288c3880858c7f0ab87f0ab57f0ab77f0ab67e059d7e058d7d859d7c0666)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 4, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (78, 0x96210975505975505a902d176c873978948764ce4a93512793517c92cb4f4a875964d0b291cf4d64cd305731315c215c64d08364d00658a8606711bb64ce8f64ccb98fbe9d21478e5b50a95b50a85b50a78d83aa4d18b74a8c464c873b4a8ac67f0c467f0c167f0c158c0d488c0d498c0d47950bc494458e93512893517d92cb504a875a76a46a91cf4e64cd31754fcc754fcd5731325c215f56500664d00758a8a77411e464ce9064ccba900ee88fbeac8ece255b503e5b503d5b503c8d83ab6d18d04c873c6c873a4a8ac77f0c177f0c197f0c188c0d4a8c0d4d8c0d4b8c0d4e8c0d4c8b07378a059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 4, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 4, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x9bd0b19a50b2998b25998e29988636970c46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 4, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 7, 5, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 5, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1368
