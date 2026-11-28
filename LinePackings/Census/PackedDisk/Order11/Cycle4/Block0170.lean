module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0170

private def images : List Nat := [
  0x31002732b34ae136522e200465a4c4009cc9c52bace157b5020196512880451f13b642019d044a8d2acc20118e9d56988080119938a56e1180443ab35b600100c822a2f6c8801218674d71a008232912abe2c010c263a754c5424101453e276ca4fa45a8100cb2d26c8b88011969acd917100232d209b22e200465a40411948855af909040494f89db500046222136bd402184a646697d2af945a8100cb280440214f89db234040921af2aea0138868556d92004309d0aad336004c219d34aeb0acdc96100612a224100a646677d00440a927b4f15008812a4f69e34011cc342ab9204282240231f5598406115489df24018231112abe2a12152011d1ab4c061142449f581806102486bcab8026e4b08030951038d00094d9a48811812835657d0488480672eac200c2411547c66c009c6232698d14602050934abab804128c8836b370a0ea00cc4cd4481840921af2aea20288893cedac002301106acaf90940220d0ab5f244255129e7610001181072d256c806102086bcab9809071a555b5025088063a693c68ea1a00129b3490480194464e2fa2a80208d09b5e801942232714d5c25180893da58d2a974e04008cd58082519127b6b083804309146ae468004e232695d45001904551ed90140208d09b5e812004819d35b6a021854645697c9422028c8a4ef90086131d35a6342014c1224fac0c812a4023a356988054848836ae3100e61a155c90200948011d19b4c001142441b37184a44806836ae2526e4b080309512018e556678a040219c2449b58a8480124682dafa3a040518938d72010465228f8cd8031182549f582006740046266a1004a9008e4c5a6838d20094daa4802284e64ce9ac14244806836ae200c25490f2b6b040a12019cbab08403282341737a0045099489d3371802411547c66c100ce232698d14400946441b59b80011888935f150082430ce5ce3430250121a57d540122003397361002228cc8a675700403288c4c5f203880931271ae0000900339716100411948935f1a0000208d05b5e812006232917c940208c874d6dac2501200463eab356334b0803094f0180222a2f4cd801180e9ad256c04a010ceacdb0428440329149df2010c27526b4c5824008664e2bab804309948ad2f90082419d35c68c01046442ad7c94000900231f159880120ce9ae3460082321d59b60a12080551f13b64022052abda78a8020188a93db041002419d3aae2c,
  0x21850429927d4803384a946ad4518404a2919dea20048332919add012240231f5598403308a93eb0408c0232914ae6e1100654aaf6c102718149ad256c0c40098a8bd33a08c0222156be4a1180483aab6c90610090449abab8c20110a93db5838d0a004a6cd240008a119d19b50011984442757a8c2011c883573a0880329914beb25008c11a13abd023008874d6dac046011cc9a57580046711126d62a1100642a4f6d6062004c54e29ab8440194ca45f24088032150ab66e6008e5091489e6281812ab5657a050301126acafa09c6042ab495b2a008c5091279e225224023a356980a2304893eb0319d09008c4d5423080484aad5a5c683a80129b34900454846746ad401424008e8cda60204622a8f8cd8061142342757a04854806836ae2004671152ac52c3100283aa95b6428224033975610440194c9a62fa39840526938d700100612a517b50030904652717a84401a0893daba80467308aa45333004883ab3595a61008e855ab4cc0e2304692eb141840241127b5751100642a917b6400118a1224f3c44601110aadaf9088033910ab573]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x261a7e131d04058b2dc4a15c4250b8211937986d69c04302ee1f028b080774874057836b4f618651d0b090f8543dd82416f4120b820787d8040a98c1e55440d913b0507b78184d2c1214fe0615b3028aa801456a8040086000cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x1b90cf4dcc4b86a0e6e36a4a61a8a800d2c49e626f8a30c57a19c1a48c80122626f8d3137c39862c50bcd0d45d5a442da388166250cae9aa25459052903fe14419f49eaf4c2b125826bce592a19dc90f99a4638a022972710d960882b24a3e29041e2d840ec02d87065e4377cd91a02b58acb3f06652063007481784048b245885624ec299184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (89, 0xce52b13ea61a33612c9949b82c78b113ea619a2574e4bcf09eca457a158db99c0e8e8fa986ac92fad38166c31e2c40e0747a702cdf62238bb0ccebd8265fcc133005bb4852dda4ed6e9296bf624d30c581a355ba17a2e6e9e4c315d425526597e914e54a618b025c8853adda7256829f2b204e23c82f2ac421c55e0abe79040f4cb324ab5c5c554714e8a71e730c580aa567294c9786a4717b512d7c2792de94013909e4c324e17c2a481324f20bc29b074f4a80be1dc552d32cda697813f4a80b52481328e4ca68917448473cf92355ba4fd107a72658a3ea5bda29c57ce4cafa895d1343b8dfa15f35d05165480729a3f441e1c06d78fa96f87a1ac43c82f19c048f8ee2b467265a73a05c19c06d84e4cb4c701244)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0xdb0b9d6c0ad13605529822b70ec01606a05e03a84d25d2744ce62d82720b22311201d883decc3165271a833b812385c091c4de49026e024cb701271b80936dc049a6d85c5b605685b02a92c115b66b801d3502f99a6750cd000f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (77, 0xff46d99bb0b6cfde12e7aed393761607d97ed3ed00ba6ec2dd3b72be9c8ec84e46da1f6805f37617098414acd5a6566486372e42b59841184c20ab261050b2e321a96ab51484a5b2564f4929068e833174c9d0f6e188077252e6c91432ac50ac6e4273530c2fdb8fc26fc7160be110835035ec48d43dd46610c2185a22f41b2887a5d345817d22835dd0506398909344446c99e836530f4ba786201f41980621709fd0887a9819ff1c1900be0a0c6f050634818db0c0ce8f5f65a16fb3a427a0d963c8a20de2060aef0bc08005c73fd1405f891e2fc48f27e24783ecb429f2697af6165f7a0d953c8a1f5e205c0ef0b6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xa2983153cf65ac65143651a88b194514e46d969eba374f3d80ae206653d7462c30ec95f403aae183053d74969eba3d5a839aacab7553cf6529e7b1157005da307e25542af6a45141505956a7ae7a53563f6962479491acfa305d0514b61e847455400a7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x95866a5c967cae0b319705990b795945bcbcc6da4d77651a89b50596904a0d6d21703660b87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1740b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0170
