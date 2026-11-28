module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1660

private def images : List Nat := [
  0x403410e595b3000d0688134b88a138803214ca5e5094048a180fb288cace17689077a880011c6146c86aeb38384891817a288c6500451852b410eb38cca081192888b38cca08138a888339020560454aed120803498e5c697120803494c8be97338801314895e913390204244552ed0110234a0e5b6b7120803298e9c6d40110235dcc8ae7594048a18177a88c0110232a0eab6f201102341cc9aeb7120803414ca3e5701102359cc8ae756d657789078a8806de55789078a880bcccca08117a8881214404a86646ef0124813ee682ead01208156c672e6d1214403e8664ef11214405646646ef330402390a95e1512006728959c59612006728969c594128c0221cc9d6d013806620938d9543400243092bbd543200253892bc5943380243090bc95413806620968d152018801314893e91120c02398aa46d3010c2431d0aae76bd613599c34b08004848a180f8a88c04048918157a88c12004538d2bc594010c24518e9ae3714006728959a596330402410aa3e5740a06056c472e6d44ad4789478b080338402214c8de924504ab18119b08eb5512789478b080856d3599c34b08095c4aa18114b08eb3848818159288c6500451852bc10e440ceb08159b08ab44cca080f92888b4ccca08117a888a44ceb10136a04a128c0241cc4ced5330402410a7de5532002538948cd964484aa18178b08e658ce9804bac1047020615aa869573881c615aa869573881c614ee86957585657689077a880b01c6146a869573a01c615e6869571a01c615a6869571b01c615268695719988013148a3ed1650045184fbc9101c676626a4019cb85c489180fa288c84848a180fb288c1020a24eec49df585657789474b0806188014d48a3ed1508803518e9a63795c48a180f8a88c95048b180f8a88c95e15599c34b0807188013148a46d37020614ee86957575448818179288cb18801314893e917404891817a288c74cccb0811a2888a5ccc8804b9b904a58cc8804b9b904a5cce9804b6c104338402494c4c697330402490a8be974194205644646ef618801594893e9185448918177a88c1024a242ec49df5854ceb08134b08a84848a18177a88c8190204a8453eed809c6056c46266bb4e15689077a880010c2451d06ae77120c02598a7c693120c02398a8ced595d14789478b0809d617789474b080754ccb08138a8881010a25a4c89df51010a24a8c89df79d617689077a8801020824eea79db51020825aaa79db3881c615ea86957304e15689077a880001c6146a86957315952a808f4c586159d4980cb4c584819020564453eed04ccca08117a8880190204e0453ead019020424453ead,
  0x188ca09517de48201968aa877c902010d0aa84d7c91630215689057de4a1011269a055d6ce71996980898d142950ce588178b08895c403410e595b5010d0ab1cb1a67601150a890d9d9c6008ce991898de8a00912791478de8c01194880cb9b902011d6a9a0b6c90233996980898d14212152b808f8d18633912b804d8d144121d6980cb8d184008d0a91cb4cecc201548b2c71a66e00954891874cece01994880897c942001d3491833c68a40952b808f8d18620152b890f6d606010ceb09136d60a00952a808f4c586409d6980cb8d18401910a804d7c944009d4980cb4c584000489114f3c68c000ce9804b6c104]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 1, 0, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 1, 0, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x118c0a1486811306e7118c0b0e0c0c1286d5118c0d10cbc80b86bb0fc5330c4bc90e0c0a0d4aa40c4bca0a06bb0b86bc0a06ba0a06b9090681090686090687081f1c081f10081f0d081f0e06018507805106018406018305923a031eb004123b031eae020057010170000173)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2b20ca3218f82f9a462f9a47263b552f9cf827bcce3110472641e910ce3e263b5b10ce3f27bcc72641eb3095bd2f97fc2f97fd2e453310cbc90b86b70b86b60b86b80b86b50b86b40b86ba0b86b92dc5852dc5861d1bac263b502dc55b2c981e2b20c4263b472c98192b20cb2a9bac299e15299e161945862863fc28648f263b4e28649027bcca2641e715a4e21b962b159fc825922423928b23928c15a4e12495e02399262395001628082394fd159fc72206e62206e42206e52206df2206db2185902085982085991f86e70e0c0b1945871e63411d1bdb15a4f71c67ee1b960c159fd515a4f81b962c159fd61a98f51799b81799b91a939417972e17972f194588184f9718487c15a4f515a4f618487b179b5516281b16281c159fd3159fd4),
      (96, 0x45122c2392a22399482395894692212206182206122206081b96643f18fc3ee4cc1b962645122b23929f4445f84445f923994023957b1628073c86f23c86f33c86ef2185924305964206d50e0c0d1b965e1b966641f58d40c65f3f13c41c66dc1b96053f18fe3ee4cd1b96281a98fe1799d51a93c417973a18465f184f9618487a3de40e1848793de409179b6916281916281a2623862f9a6226238226238a14868526237c2623752623792392a12206133b222423929e3b22263c86ec3b222a3b22321799d43b222c3b2235081f063a1f072206f7388bef391f84391f83391f82371f27371f26371f213887f0371f19371f17371f16361ebf361ebe351ec1341ec7341ec8341ec63398263398252495dd23958e239580239587263b572c9818),
      (40, 0x2c98213f18f44ccc1a2c98153218fa2f9a634b62ed4ae5272f9d2027bccc40c74610ce4227bcc53096142f982049caa410cbca3887ef1486821486841486831486861486872c98242c98222dc5872dc5883f13942dc55e2c981c3f18f548630b2c98162a9bdb299e1f47e34140cf9740c87c28648a27bcc9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x2c98236012245f45e52c981a1b966b59922b5e45d11b96301a98fd1a98fc1799d35dc5f83de4b51628345c0b8c5808f75b98f8263b3a4862ac2c981b2b20e25b98fa15a4ee5ae3621b9634159fd01a98f41799b61799b73de2ed15a4ec3de2e2179b54162836159fcf56861859922c58064d5781175686e65506f20c4e3e263b3f5462af27bccb18474615a4ed1847451628350a06b70906825381585280e45187485187495005905005924e15bd4f252a0fc52c2c98204e161415a4ef4de8451b9614)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (85, 0x7306457c9cd96f0e02708da73096157a1f79708dfd7305e27b86a47b86a37a1f77740d8a7305e37306462a9bda7a1f76708e14708dd87306477295dc7994e96f0e277812257706a92185914206d4760bd2751ea3740d8b7305e77306487295d16d9b481a93c3711ebb708e13708dd46f0e1f6b86496e85bb6e85bc6b864a6b864b6985b76b864c6a05b96a05ba6d9b476c8d976b86066b86106a0596698592620c1a688c00620c1c620c1b65070961070265070a620bcb620bcd620bce620bcc65067c61067565067d648c3a678c08648c3d648c3c6606ca638715638716650aff6508b8650adc620c2c650774620be9638689648c3b638714620c4a610749)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 6 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7d0632)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x9f538e9e4b309e4b4e9dcf459cd38d9b3c019a46b899115e8475bb98f58f974a619611ff9145f58fc6058e120095198c94998d93855290923990920992cb4c9145f690f5bd8a03618fc7288fc6068e12388e13078ccd878d64ee8ccdb78be4ef8a05598903c788930b87494986f5c68580cf8412028383638200d08183a78080017f803f7e0030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1660
