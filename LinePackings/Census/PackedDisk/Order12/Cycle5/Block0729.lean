module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0729

private def images : List Nat := [
  0x128c408d1b39731228a3008f8b276012d03090fab57364d427101441a1720151b327479c692028fb2a3269c6958db24de0fa180474c06ada0a121a541af2009457d22c50acc300919b935658029d150321e5010d063ac895563726121aee0351a5009d641a0c9d56512a92200cf6c2e9655d01a6e03496510215619d2baca981af2009056d1ea009d641a0ca4d65750069da0a121a5919cc10089aaa3604aed351e35962802ad3232af89c6941a0e1008bab27601154309117c9b73008e942b66246b4d5d01aee0349a50091422acd7c4f3100d0a225672cad9d98e1a6a034165b4d8e1a6a034165acd8e1a6e03416504d8e1a6a03416512254011477da2c0091422acd93cf1332ce2004b8225412a48200cd83ab61220e200cbab276008ce51197855330524461850521d65524261010419d613ac83008d82a541224a3008fa3236619d6100899aa340328471852522161224a81814611d641a54009457da2c91a14009056d9ea01a12009056d1ea059847185252215532827101241a16aa5d01aee0349a514248718145119680af5019c55cd2c802b711a495b4af702d511a099acad9d8028d14e321a57029230911bb4ab102d1511959a4ef8d0069d9ca121a512a33011874d6ee019af1228b2c676102b3511974c4ef80a8a3008fb31338d002bc94e321a581acc100899a9f401ab0009056c9ea102d4411538bced00292309117b4ab012f5122076cd6e00ad52220b9b4ef00293119c98acad1410a3008fa32d313a083008d92a9604c46611d4442ebb8d704d5cd918045468261012419d6156087181251196058d0611c895563b029122a6d79c6912a50200cdbbaa975606610124095604d84718545221758eaeba6136100633ab3011834c6ca12ad3011878a6aeb01d351190aa4678015671188a4ce39b1427101441a179b806ada0a121a533af0009056ca8a122f5019c55ce2c13ab3019854c6ca322f2009457d22caba066101240956122ca3008f8b275659427101241a154ba121aee0351a502ad4309138bcadb30029d150321e5b31427101241a1500a5722a8d7c4e933af02004b6a254201d3b2990aa46712250200cd5baf5201ccb2a70aa46720193b2a2eaa46765671011433bec8ab271011433bec8032847185252217039848185452257b3271011433be8863ab3011433c6c87021551192ba467ab1d01a6e03496503271011433be88001d351190aa467341cc100899aad433acc100898aa9233a12009056d2ca12217019c55d66c01296119c98cd6d342f2009056d1ea32254009457da2c142f5019c55cd2ca38069da0a121a501a1523a6dbac6900a1722a4dabce9,
  0x1214c30091b3a7540a9201a056dd6e40a5701a056d56e50af43008f8b13301a044095573277342ce408136115412a48200cf6c2b661af4100898a9f2122ce200cb9b234012cc408d19b975]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 4, 4, 3, 1, 0] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x25950b24458321e930230b5a230b580348d00348ce22e30521e94621e94121e93f20b3db20b0141f67e41d57431e72601d56341cf0c21b67e11ad25b19a5b219a5b119a5b31437c21437c31824261437c41732db1437ae1437af1437b4162c1e1437b01437b11437b51517ca1437b91437bd1035481035461035491035441336831035420d3ee71207340d3ee0110eef110ef20d3ee90d3ee60f45100e3f230d3edf10353d10354010353e0d3ed50d3ed20d3eeb0d3ee20d3ee50d3ede0d3ed70d3ed30f450f0e3f100d3eda0c02f50b01dc0a1d250a1d2709159a0915a00a1d2a0a1d2c0915a408afc508afc7072056069ef005adfd03253004e82603252e02534801631f00c55f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x2c61c5276dce2c61bd276feb2653612b693e292440276f6e29243e2aa69829243f276f67276f6f28eaca276dcf276dcc276dcd28eac9276fec26535e276fea26535f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x37cd3237ce9137b1e334b4fe34b4e437b1e233473137ce9237b1e5368ad5368ad4368af433504435642334b62134b5ff30b4b534b4ad33472d2ee4222d0e1f2d0e022d0e27328d972f2b51316b5130bf3530bf342f2b3930b4f72f2b852ee95b2d0afa2d0b222d0796)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x4a47954a47964d532b4c652b48a26248a263110e88110eee4b8f294a47a24a47a149eabb49eaba48a26448a265110c503fe32d3fe32e3e28203fe32b3fe32c3e2de747e49b44459a4445993e281f4445a14445a046229a4622954622923fe33040a6003fe3313e2de845458945459440a5ff44459f43c7373fe2bf3e283824464f3fe2be42e12a414c1c40a5f73fe2c13e2e073d80e83c080a3b01cd3a0693398690388177)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x5e89ed0a1d2809159b0915a70a1d2d08afdd55a09605ae1b03252204e8db5dcb975c929a5c929d5b45c65b45f05a0a0d5746a95746e02ee3c72ee3c959515d57467c2ee3cc328d925805a15746bc5746825746f956874455c6bc2ee3d0368af637cbfb2ee8eb37aa70541bb8541bc050b7b7110c5452d36f53078052d3714b8f2c51efb250b9b450b9b250b9b64d54e84d54d04d54bb4f82a24e0771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x230b7d0348c821e94421e94a672f0d66d5c51d570465654c64d928621bed621bfa621bec621bf9621bfe621be0621beb621bf8621be3639b56621bc9611b7b611b83611b7a601de553072f601dea110ef1601de4611b89601ddd601ddc601de35f0152)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x6565d02aca9b686d706b3806276fd7686d57686aa8686a8b6ae1d02b6958276f6b2aa69f276f6c686bf4656597656568276fd8276fd469e001686e0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x4c658f621bd47c6fdd89e7b008afdb4c65504c65524d53394c65414c65435745922ee3f64c652f611ba1611ba9601df3601df8601dfc6eae146eae176eae194d54dc8869ca87698f5746a82ee3ca2ee8e85746bb2ee3d12ee8ec86c7cb76d63b52d36d4c65458560de843bd08353652ee3f4611b92611b91601e04601e03601e028213886ea84f6c46536c4f8d6c4f8b5c92935b45fb6c4f8a55c64a8108be8088287f86af7ea0292596187ea2da7d1ee824207f7c6f6879e05479e0437b90fe7a8cad79dfff78535c6e99c177e2c477e2a62f4c622ee95976d66475f0ca7457cf73725d72d245715c5a1f67e31f67dc1337bf7040dd1337bc7040e86f08416ea82a6c53446eadfb51e7176dd1e82f4c4e2ee8e36c5343)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0729
