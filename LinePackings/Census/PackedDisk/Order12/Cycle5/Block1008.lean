module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1008

private def images : List Nat := [
  0x467661122551e71556e30268232d115e6e202a8341ab35102012ec54e2f35142012ee626717552c2026612ad134902012ac546ef9808ca5cd17a84804ecc239268556332880122d46be3315606012ec74d2b05dc6122b06957332840232934c6cf0204675613595b732880122d26be91a808cb4cd17a84815a06012ac7266b159c6012aa64669100cebd5138b08a0008caccd17a84811006755499c596110068558b9a5d67008caccd1b2848100ceacd11b308a04d446563748cef03a16aa4833cd8a7caed40a86011511308033ad55a6713204022a938becd055c464ef138d2b8d66c2012233aeb0204685e55595af95102011ec55a276d2f2409e601151138c0232b68a66b6566e20122342ebb4e2c2012233aab11006755574cd913004895dd58a88c1180475e554ae0d7008c9dcd1a28487de8a20222332694de6c2022612a8f8cecc2012233aab4de2c2026233aab100ceadd138b08a9de2c2012233aab04e2c2012233aab8ddea20262332a97da4a202a61220d8de8a201e61224d100ce9dd11a308a95e8a201e2332295008c8dc53ab8c830804552177b5127d6f2409a0341654de6e202a2341ab522978bc456c8c09de2c202a233969008ce9dc956c10a44a977b4455c0c0232978cc095b8c27de34409a0349658d64a202e6121af1100664917abd50008cc8dc93a390a3514400af2435f105eb0309aa449e53494400af0436af1598401a7072ea915e2c202b2339691558401a7672d3104eca2323548cef945f7a28e02312313880342b76ad336594400a32451e734902012f4545ed34942012f46262f14dc6012b66452b3598400a7453e299808eb544b6c0c804902342f5595af310024598f8cd5531002451977c55304d84546af38d3732840232d54ce2f038c2442b769573310024518fbc5533100244995bbd511100674d554c5960388caa6071aef211804656134add731002559d19a5956008e9d44bbc0c81100684d955a5d60308ab466f38d355008e9d4576c0c8008d0adc8d7c90a0008e9d44b6c0c811006759499c5945008c8cc55b38c8a4eca1022e23127bce8a1022e231271100665111bbd52008ce9d48dbc10a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0xbcd9416b4732b43bc5279809b9d01216c62343b8427acc675908f297c1dd99836c13c676ee0bef6d14ceac27215046fc9878d570f21ac1a14b42a698854e900a63c2134108131f60363f204c7da022be408563808e1e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x212a11384312814334fa9b01aaa803cd9d676d4b8e0c2718ef5536c5e46b301ccf49b98ef54)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 6, 6, 5, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x26aac94a7a7e927e1918715a2376b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 5, 4, 1, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (23, 0xcf41698d68bb3d052644c92c6b4598d68aaf5f9c60df5ebd7e7d7afcc078d525c6ed6b62c4561ba9ab9af0557344aae69155cd1a9a109534206022b114039ca78630)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (46, 0x1e22c84063787dc8ea3d2e30794bf3f07a7788d08fb8dd5f721332265b7a97acf52f5c6d8363f07b47e0f66fc1ed9f7248bee4a27a9ca42720fde24ad3c4fb878a0a41e3155d87913a517574a2e8e40f3d6c3c4380c607018b6e0317dc0631380c5d6f237ada61b1b4c35b791a26d30b0da62f9b4c5100876f021594d4363da02d6a7859f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (32, 0x867122cf1641f71bc3ee427857574f52fe5ea5fd41c41b7e1562fc2ac1f8559bee4a37a9d10272069e24c2bc4fcd78a0b41e3bcdd28beba517c7207a6b61ce1c06a6380d47701a96e03539c06a4b791b06d30beda62c0046c4a7859e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (20, 0x9a598130e714ad72b149e3494a3b448519a38c8fb695457a9d152f05c6528f349c7db6d2b5d2074ca40ea14719268d931d1578aa22756b69517)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (21, 0x33cfcd631dd0cf3ee18c770318ee6631dcac1679582f93cf5f9f0f1aa8b62bad548a42a9147552292aa452d548a54e246a9c48d2022b654039d27862e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x455e06a074ed4105062af27444eae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (23, 0x15e431a934970f2981a4d25436c1b69349452692614ceaa2720f846aae878c5aac1eb954138826398544f70a8686a131cb29320d536795a4d24e021e4c08565d10d96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0xba3e9d34b31261cf995ae58293c6d71a09090a3491ae51b73def6a99e6cb49cd8d2e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x8dfe60f1abd513d3426857808b20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x8df940f1ab3513d3826821808af8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (11, 0x17ec0810286518efadbd87d279b3aa81d39dfb66f31deb663bd66f6e0598ef5a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (13, 0x232867ca68b78fb3cf1f67a646b15c7d9eb8885fb0b439d8e78aaf63a15f3a1f0b426e064bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 6, 5, 4, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 6, 6, 5, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x666faf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 5, 0, 6, 6, 5, 4, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0xd18bc492914925dd1e78dec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 0, 6, 6, 5, 4, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1008
