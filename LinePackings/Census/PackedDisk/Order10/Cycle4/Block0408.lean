module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0408

private def images : List Nat := [
  0x1100a43ced9c04a90106695f074d90320aa100041198e4c64a12004828ed93a6c8adc6408040008a121b171806730044c54201802720ab83000230465c5c8000462312f82a0e648c82a84000048228ef83000638c82a84020150121b3718024188c8be4a011861220f929c6830044cd42141c0411875480242804645c6039803094544142601067963201882821ab938041399349e2a201823224b83804131d34ae06201861220f928403288c8a66e008c45322f92006209c86ae12008864396d9c102838065cd84100c8229f1930c0240486be4a00940419a57c002520066c5c40090e01971610c01408e5a66c008c4429ed94040220d06ae6e0100a644e34b8003088a7a62c00082321ab839d03018448d7214100719656c80e3018448d70000c0611235b8061308a7ce0850082921e78b046021527c5840184c22a2f92046041126bd44008c462a299b84032912795b051012121ed818002094879e2c100c8849a55b8041194c8be4812010549e761142620067ce04018827224b83102540066cdc42014c119d3820c07088a8a66c101062322f928041315289de80104a64a297180450986825d23008e1220d928c01388c9a62a008c442a4d83802410cc8ae6e000823220b73006111cc9ae082018a121f3818067104a8b64801182521e78c8806094879e323080e232698a8002094869df0008c4629e98c88050986825d20104a332299b8000088869dea00000119656a004119914be4a0104853cf1930045091069df2300446452b9b84603a0b2b648100c4441ab9b8460410d2be4a50082441a77c806209106ae6e2300a944e34b804309527a62c0088674d6d82080638d05c9020114233a698b18403a6919e2a008c4549ed82040222136adc600082339698b00000d6c30089000034b0c02280000804525863081074d69610002091069dea008c4549e98b080508ce9a62c010466291093c043090a63e5020048530ce94404119106be4a408043396d9c0c4009914ae6e138c082cad9204033912695703080474d698b046011d35b60811006441ab9b8ce1020b2a66c010c26452f928044094f3c64c5088093ced820041219289dea01046549e98b002311914ae6e,
  0x102740065cd8412080829877cc044095069df212804920cd83c404188a83e4c301c41220d92840510c89360e009c80197161006101c8515b112804440cd9bc02220cc5464e120068288c93c4a30208695f234002730899ad93011c61220b33840821456cc483020e595b233040939055c44e01a0822a4d01880731235c04a30110695f200944332299b8022010a61df012004838cb9b5422011261df0010c2549897c0cc101d041573140064288c93cc800a0e22e6d6188074d235c0022011051dae000046184872c00100c8515ae00040339055b00411a4a4360f50804920cd83c4a2011261df022840649077c40430a0a625f3008067208a834041214c33a5133840641055cc041198a43e5101840639055c4044098a79e32010c2531c98c8803094c7263200080331235b848201d051db340804838cb9b404119504366f200c2549897c0023010e595b03008e121b382840220ce5c64c12200719656c8ce8018448d7210090339699b184049513bd0201142821a77c880130ce4ae7010086521f1930045304674e08300448396d92004628487ce06000c4129ed82004031513bd0200086121af828c0111cc4ae70008c8229f193202401c6595b200900719656c006038482b60a000443312b8b80c238d05c90250082821a77c980219d058d33008ca232299b9c4032091ae4612150019b3710067088a8a66c10090449a77a98404dc91ae06011823224b838024014471d900398600911511c68018448d721410e01973610061388c4c64a3081072ca99b0081408a3be4c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16320 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x40d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16321 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x182a18289d00497ec06bc4c085fb00c9d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16322 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x324e785c52a0a0a5412273c2206a8380d5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16323 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x1d03501406a86c30e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16324 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16325 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16326 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16327 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16328 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16329 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16330 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0x23034c4006987830b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16331 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16332 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0xa947e14e22c27031c48157090af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16333 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0xb708d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16334 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x638480bf08d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16335 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x22345e43711c82d178fc9cd1eb8fc3a2bdc70e3f0d89c71a17d6240af4485830cb116)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16336 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x1442bd288548510ab89e4e39345281963a24a031c8e57b91cb061d054829c74492a3f11caf4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16337 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0xa84e694cbeb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16338 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16339 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16340 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16341 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16342 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x3113be61c3d8be04b9702e82d95e65b0ab4b384a15f08c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16343 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0x8b4dbd11686a19a3a4226de832f75065f19f0bdd40b4747e2654f85f19ecbde3d97c8782d04eed229d1a45339682722650e24ca1bb4703517bc6d691cd45f21a1a472e05da5c2d18ce176994b46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16344 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0x1400530a947c4fb70c9d8f853414ea645371528fa780b7124e3025c27b4938bc948f7d24e2ea4723848e66e8e14991857aa302af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16345 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16346 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xc468c580447b0089161933ec023197ee331e0b2d5ed710bbcdfd71a122db19d5a575e672d01645432c1c6a3894f0afcd155b9892ab31b54ad9ca70e914b94e9702e02e165e670bb0ca5a2a8f0b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16347 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (27, 0xd5975d1168734a3ed4226e8832f5d065ed342a5040b4767e27019cd4fb36a5165b574782ccd7b1e2326a1d339688bf2fc8e24dd2b74723517c0c6a87cd45f31a1a482e05ca5c2cf0ce178194b49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16348 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16349 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (18, 0xd48421a908a21b87e6a715dc44c68f5c801c3978e0bc19bed5b29c3a96e32e8da0eb0d0d5cb672646b6542c652a94e1d2a9729e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16350 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16351 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (17, 0x1a90867c17c4f62240a65e9bd6eb579637ef0cbf5065e99a8be2601120c02315dd97ebb719a75637ee9ba9dcf8cd3970d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16352 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16353 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (31, 0x11f251242e3e47c9478e3acd095ae236a52c45d0c8cc8eb164db222e9ac45d328ab53d1330f222e9bc39a9b3c05b0fd81d0e378243325085e5ff095b5e0c463c11033810a78495222024473f8bd43c05a6fd81cdf77521871b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16354 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (38, 0x28e3e151c7c0a5b4114826828e3e099cfc233b708673efa8ab46d08c3da036ef406de27e08b19c565339f7f3d2f86523e9cb502d96a9084d148a523e84aca6f9dd6d5392f41c053d4debad9a17b932cc5261999cbf30e9694290428665a75c4ac502948f9f27c5ee4b97e48f1be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16355 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16356 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16357 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 1, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16358 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0xaa00c954015aba17adc4075b083c76c673edece6db19cdb5dddf6801e2cd892590b51b089e55a13cac43a4d84a51af62d75d2d46b4528d601e3abe1755400d2a603254c0560f05eb5101e29c03ad37124)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16359 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (68, 0xb089e39217d32a3f9d44077aa005554008768466ec84c8d8824fb104dea800855000cd8823baf672b5ad27deeeadd5d423a86af6bd8a869b19cd268354dc61b0e02868d9d6d083ed5ec51af6b906486b2cf40fb7b5cb330babe6175fcec0f3900faef6b90e10e55cd8e157e8282fb489ded72dc21c9b985d872d4886543bfc90d67900f1b1f959d681cfc6c1918b09f31190ce2313ac380bd7b5c8f08725608070c00dcf7e4acafb494ded72fbc61c761078ac85ab584a50bb617174c3483c17cdcb098)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0408
