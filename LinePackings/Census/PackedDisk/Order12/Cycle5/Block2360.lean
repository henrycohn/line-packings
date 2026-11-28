module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2360

private def images : List Nat := [
  0x820536dea033965510147cae233229820556cae033965341d55cae023123341d35dea023123028927da82441a7028927d2e2441a7b00449b8d0429941cd2ea59855c0c0349b70090b2be91900c4a20507315604a973090a8bda5052d23090a8bda5b91408d192408ce05a35119cc4cd65619d0200575c914520527da80341a5611c09d955818485100e9d982342a9991808d955718489090a81814b308e71200ab157918481d52ebae079b08051010ab1c234ae95100c8d2c233a6903a155118695d2371a12200575b514b3269011d138d751a66cbd5c78a880a2a4261017820ce011ccb2a6685523b20536c2a033965359d35c2a023123520527d2e0341a59100a7de823322962a8271016920d0059d35118685523120066d24a23a17201548b2c2449e799eacb45434b880010488aace34a8d0388a8185665112150066a24a23a17050468a89243996158047c91033154509127d2e0341a5b88048d148339936514271016920d01aef09d5c56a0c01a6aeb4d855c0c0321f40094d2c6d371a48200506d15633ab3100975a59112a96300927c58912acc300948cdc981a88200526bd5601a125090eadda56514271017920d00091271a0aa5da5a28808d992408ce4b080acdd6508d0839350118b19e762aef27b6834c0c09b0804d5d6508d033276100954c54f349b40090b2bed1755330118b19e369b0808d95571848342ae100975a59304af53090a8bda5052f23090a8bda5ba8808d192408ce04af03090a7d5a51b6f25d6057a0c08a8809d994408ce1aef04d5c56c8c0052f122a686bce361a122004e5d11660912200ca7de1571a54200505b51605a7112a8c49de565a69011d138d75b30804cdd4508d03a6aeb4d835c0803008c9bac25522903ad351186855237314281016a20d29b14271016a20d08d9427d10c200d2919d55c2e02312314175019cd2a676149b701a0f2aea901a8d84ae879563aba06610179204a909567a28023227122ca300947c59302ad43090c9c5e541a156cae023963b314271014920d033a12200575b51433af0200555b51212250200d46add7819d35dea023123809126d6e0229e7409547cae0232270398481856a2912819d55cae023123b19d35c2a023123019d35c2a02312333a6c100954c5561228a300927d99133aac100974cd516008a8da82449e703a7711a0c4d565bd1427c90c200d0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94400 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x4787f489922513244204ca543d8b0748cfce91959d3b1040994674ebf8ff9ce1ec6373a75e471cdf4cdff299bfe9337fd066ff98cdff199bccf36ddf4515becdb7529b6ea628ae026db6e4a2b811adfb328adee14a74ccdf6719becd19772c66fb4465dc199bed0337d9e60408419c058288942eb1f447c510af4ec9456fa14a4e80a227ca2c9891f17c14a42e0a2254a2c9991f1452cc4ca57a694a2b8013b3d614a5ec0a224492b9491f11c20ced03ed838752f78fabf61d40b832ee2065dc30d32e419770832ee1c65dc28cbb89161bac0a3738586ea8b0dd7161bb029503045f6b08bed4117db01eeb5045f6b87bad7117daa243afc45f6d07bad60d06301460002507c03332b05112006edec06a0380d408),
      (96, 0x859f686dbaa13e883418cd54fa184c866f18e02336493a81e11c0ce0260783d259dd07fcc5c6da7c5832e43065c55fcc2ed5ca6d832e1b572977cc5deb9c23d7f30c3477b972cda271cc911dc8ab570022bd3528f02f1df95c95e9ae7b8f0af35afd9a7913477a772cef271cdf11e05d3bf2b720ceda8132910f62f204ca275c918e59dbdc267c370923067c64dc255c06a6703332701a80adc255806a6780d4066c97005d5accbab58afe6196ae532d5ca557f30d3477e338e646cd3cac93582926adb561226068f800d1ee322825637c4ec19725832e3afe60e5ce600b4885961191ab08af543e0096c0ed2360429ee434787daa7b9d94f73c27b5914f6b269ed75940683a7b4914d694496cb71236081b69ec),
      (1, 0x1b6efb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94401 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94402 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] 8 191 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (36, 0x118558230ac44615908c2ad11855c230ad04615a88c2af9b82c4230ac04615b0fb60a1f57e83307cc660f88cc1f29941cf2f0e1a5603907c1da9262181f07703e0edc8bfbf8e2547186cb50266045d061644d111190de2321c3da20a5615ae813304e91a0c3677b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94403 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94404 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94405 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x295d6fd1cad2a39333469df68d3e9501592a02b3d4056627b3eece231f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94406 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x5386b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94407 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xc567ff8ad0028d82ae2b264c564cb8ad06715a0d51ad80a361f2c85cc31595962b427c5685168b42e8d8a4e39a28c567fd46c153159b5e2b36ca35d778ace9b159d3d1af27c566db8acdba8d75e62b352c566a746ba200d1e601a3ce03478fa6eb634270de84e1cce469f945aa191413e2afc5c55fb98abf77157e362afc7ce456198900f28b46e49f44c74d518acb7a8d6f5e2b2dfc565c146b7b315978e2b2f2a35c158e9a9b1597851ae09c753338acb128d6e2e2b2c5c5658d46b71afe70e4e234fc3abf78757e983697605cb3bf9bc0c1b4b6711a54e2332bdb6bf77864aca178dde191b8e784d5d00eca16fdb62599ecf456932aa7a97dcf531bb285b33d4c82c5b07d8b60bafd4a3590d56aa2b6543caa),
      (43, 0x14aeb637df6e6fbedda575b34aeb6a95d6defbedea575bbbefb7f7df6dd2badcdf7dc162d83775dc56ebb8bdb0c47b61893642f1eb96a8d51885aa310f546225fce1bc59de18b3bc7166e762cdcfc59e758b3d931679de2cf65a3991f4733da8e72c58b611c59ea75515af15959e2b2b4c568538ad0aad168651b14a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94408 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 2, 0, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94409 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 0, 5, 6, 4, 1] 9 366 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (10, 0x384419f08834e1106bc220db8441bf286bee50d7fca1b0388358f08838)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94410 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 5, 6, 4, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94411 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94412 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94413 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94414 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94415 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94416 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94417 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94418 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94419 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94420 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94421 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94422 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94423 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94424 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94425 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 5, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94426 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94427 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 2, 0, 0, 5, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94428 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94429 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 5, 6, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94430 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 5, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94431 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94432 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94433 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94434 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 5, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94435 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 2, 0, 0, 5, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94436 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94437 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 2, 0, 0, 5, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94438 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 2, 0, 0, 5, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94439 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 0, 5, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2360
