module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0784

private def images : List Nat := [
  0x11008551f389db712012341b5595f70188254ae97b6b0008866522f4ae760104c33a755a6370104a4522d79e760104a449f569e371008a652293bef230050449af2aeb6008c46522b4bef210088549f13b6b65080c23a7549e37018445522d7a67601046442af6ae7600082442a76ae6e0004033a655a62c0104675a6d5a63400133610103094f000046452b19df20104895deb69e340100c5523279c6950980242a74ddf2201ca656633c6c82018ab4e233be880104e342b76ad3330202451ab2be7610106855af2ae760089033ab34adb7230165523279c692018eb4d271aeb00104c5523779d3320182552293bef201142442e76d66e9d536610103094f12900342e56d66e70090b55271adb20094023a674d5b00100e8552d58cf33005095daf2ad35008c465a6b4c5f400904551ed3c67604d34610103094facec34b1c0341656101674d3558cf10100c74d3558cf10114244ae77b6b0011c6856e35b64834a00232e34d5eaaa6777100a11a0d2380c55a7489c690184465a6f8a575b26757100a11a0d02882342e9ab5f20284475a6daa4f101882552e98bdb2010c244aeb6be34201ccb4d2b19e34008c475a6d5a6340104685aaf6ad33009446522f3a6760388612251bb5750088675a714adb512a80342e56cd2ebcd357100a11a0d00900232878cd6e50ac023a674d5b001a00232a34cdea00940342a56cd2e0090033aa55ce2c000447526d5a4f1acd36610103094f000446522f3a573000c012a457c52c001337100a11a0d20186122517dd752014244ae77b6b09d63761008119cb008c4552e98bdb20008244aa77b570b4e3561008119cbbce3561008119cb0008233aa99adb00088665a6f8a5750023361008119cb000078b140121e50000d82044019cb0000f6a0503008aa46f25100e3090d0184454ae97d5b001002442a76cd6e0104a451ed3c67600040332654c5ea1008675aad5cd312004665a2f4cd75bd5f36a0503008a008c4442ab6ddf202882442e76d66eace365100e3090d00904652eb9c4efbce345100e3090d0118244ae77d57003082342a95ddf2b4e345100e3090d008c4552ed7c5338d6765100e3090d02044551ed3c676100d044af47b4abb56715100e3090d056715100e3090d0184465a6b4c5f42018244ae77d57020142442e76d66e0114233ac99d5b09de345100e3090d00082442a76cd6e1224033ae55d62c01182342a95ddf2046745100e3090d2014233ac99d5b040a4033ae55d62c20182342a95ddf204e345100e3090d0008233a695d5b0000446526b4c4efb46745100e3090d00044551ed3c533002325100e3090d0104a65a754c4ef,
  0x90675ab19acad011ca1228dbc4f301a02552e99bcad1298034ae57d5302004ea5e674adb07100cb4d2b19e3461014b452b19df2200c2552e98bdb23008244aeb6be340118a12255bbcf11008685aaf6ad331008675a6daad312004ca5e678a56e2004665a6f8a57530812451b1795771181285da9595f41181075573495b730810449b77957512ac023a674d5b010088342b35b5f7100ca232754c5f77101664d3138d7500082342a95b5f2008c444aeb6be3450082342e9ab5f2008c4442ebab5f2300445522d7a6760184eb4d6d2a634100c454ae97b6b00308eb4d271aeb04da757100a11a0d1100ca5e2b49df26008e342b2bac691290023ac79d5b00288244ae77b6b03005075ab34acad61016a452f38d7314240332e54d5ea7009034af46ac690100e64d3138d750100ca452f38d736100eb4d3138d7501186122517dd75056634b1c0341651008885ab35b4ef11808855b3595f73004e65ab19a4ab9da3561008119cb1100aa5de989db2008c454aedabd31a5e3361008119cb1008885aab9b4ef9de3561008119cb0523361008119cb0563361008119cb0184465a2b9a5f43080e8557769533]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 8 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x110ee01008b4100ad90ea6491016aa1014100ea64d0f88b10ea64a0d00d30c0f5b0b8c5803b5180a82f309940c082d6d079b3d0682230580da04013a03b51702813c018022018021001a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0xeaad80eaad90eaada2312742292762120fe05805f2085d01caadb1f168f1caac817b8ea19aaf31896dd1eb01d0f968a1d1aef1caac91b1ad006826b06826c06826706826d06826819aaf21a9b3619aaf412170818a0de17b8e9169af506826906826a068266150de714b8e813830f120e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x100ac4101686258d4f240000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x29788a289f9c2705cd26005c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x2bf88b2af889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x1008d8100aea3431ed333a31333a3230304f3030503030510f89c02f30442f30433209b93100ac3102982f369a2f369b2f369d3036a23036a42f369e3036a32f369c2e81032d8b242c00272c0028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x110ee510091e100af8112d151016c91014924153330f891940689c3f823a0c0f5c0b8c5a3ed55d3d04e2099489082d6e079b3f3c04c83b023e3a049b39ef9038848c37803436003a354dc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0x63cd806ae1444edd6439ed014953b54968c85d59a9695cfd684e0e684e3a684de848ca1b63cdc063cd906764e566d50e66d3e4653bef42a743649a7863cdc663cd956050aa4f704c62ccc262ccbc61e4f060646e5f16b85f14325eeffd544cbe5d5ac50c0f87584b0e5cdc8d4bbd5f5cdc8a5b84125a0465595ad30c2daa0b9b3a4f6cc35819935827cd544cc857997057990f56850d5303c25538e8544ced5303c4523db551ce3351ce2f5073ce4f6fd34ee6774de4184c6ecc4bbdb34a6521434d2f4963b047644546640848e3bb47644046691d454b1244e404434d2e42cab3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x6b83cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x6f16a96c9b2e6f0ad86e80396d002b6c8c4f2c0024)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x7ec02c39ecf27d45db695cfe684e1248c6fe7b196e66d3e37c92377b19747ac02b62ccc779998e79999a5f16f37864ac5b84117753e00b9b3976124e7518e05684ff523d3151ce3674720b4f6fd247644273c5f47246be44e401100b2010170c0b8c59079b3e70002f100b103430e6333a307100812f3699700026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (68, 0x984a565eecb55eecb39bcca69bcc9f984a635eecb45eecb2984a6f984a7a9a6ecb996368984a7c984a7e97dabe963d6195dae51b0ebd1b2cf9925a7f18998439e8980f96b11d19685ee9371b1adb3c03f65684d918cae318a79594c64d0f94221d1906930d5f925a8191840b9083678fd0aa8e4d958d030f8c997418bbff8bbbf0800df67f199c89304b89304d89304e89304c8a8fcf84304084304289304a8430418936a18936a088198b87923d8626c30f96e78598d6842a111b1ad383022c82022b811271800df57f1b30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (75, 0xf8ae30f88c90f8b04afca11afc9d2b0d3c5b8bbf2b7d9a239e8b1b653d4b560f2b4e4b1b35436b3543fb3543bb24642b2463ab14a02afc9efb0e8daae27eeafca7eafca6f8fe46eae199aab999c8626c28626c08626c1ad1254302a14302a152f2a10302a13ac9960ab9710aa403da0ce6b5eecaaa9dad2a0b110a73bfea0cd088bd390a88f82a88e23a73bffa0ce95a0b1eba0cd3397dab25f09cc5eeedaa6d55a3b00b2a189e8a5d05ba453dca3e4393b029ca283c4a18df689304789304989304889304689369fa0b0e42e807f9f85fa7f0c519e92729d0d9c7101059c05fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0784
