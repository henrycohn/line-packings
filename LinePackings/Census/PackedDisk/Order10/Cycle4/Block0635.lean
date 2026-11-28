module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0635

private def images : List Nat := [
  0x201f092846624808c94c119c91218401a5072d027aa50019a533a081026c228ce920408308a012081194c74c48510068399333944009904484861006541d3011c811a4a644047204682992121ec2025032e511008a625e7012704094c338047c902530d083880120cb934047184862a1358a6e30208232605b8c2611100096e30208230028b0c07208a3316e9440448c049b98a122273c5af92869200cc441d301163409b03024a238029b8c822a0d834024496579e3258d2e3b080201f250986441029b8c08288c6c0ef928a8102405b8c26111098a2c301c822a625b8c08208c90a2c301c82284e6a213019657194400a504344e52213019a571a081026c22a025b8c09208c6194400a4e441c29b0c08208a0196c7400241413119cb8a4ad001f051046624028b08a3224f01944009d0434066a0408388a120c022a4d7c4483008a8364f039023408c9aded3c64a2a040019440098e44006820407308a3304022a698bd865cdd0009051408033a4d5a44e200cc82e69801f251046624126115143ce3048c24414f695a6920408388a0444674d895962651002639120408a93d0d38c4f0119251e293a5f19b06b202510118979c6b64c04726271ae426c0c04288e419ea102502318651002741121bd31930ea201c04cd843095180a6e3010a23106928408388c81a48101cc228cc5c1d301123121ae8480451c4a7c1120118784c803390d58e0d00952415e750a2c202483384b019d3695313444022a697b4102004872da7148c022a0d7a44a718044499101a6c2384882c50200ce4366b1226e3020a2319240804745478196c74802414ce510029410d7196c940024144e5100684d89331020125153c53200ce8356914c80331cb8a6690119158cef03a4a230d048c4c81804549c974c402320b49ccc4080474d5164c40229c989cce5080484d8934080121cb934049c0c26290f0126e3098a44048618048494f12186011d0548048b0c29290e]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25400 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25401 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25402 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x50e5814397050e600c22b0308c8000cd0003380008a00033c0008c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25403 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25404 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 3, 5, 5, 4, 1] 5 29 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (9, 0x20309060adc182b8060900182ba060aec18242060af018243)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25405 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 0, 3, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25406 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 3, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25407 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 0, 3, 5, 5, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25408 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 3, 0, 0, 3, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (41, 0x7892c282348998c72526a489883226208898842526ac896df225b78896e01e25c8949ae0e30c438c29225b707899920054c8018320064878e7f1c1414680af102c4c40f3e18a88059b0e0ca6e856b6012a6bc4a9b00ca74832b77102e3040fef0e30b438c2f0ca76032b7c0b30002ca9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25409 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 3, 0, 0, 3, 5, 5, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (31, 0x2056838154cd89d435c71ccc0ba050ac0142b1050ad4c5ce33143a8c5ce43143acc5ce53143b018551061548ac50c2ea818baa000e429c18554061554ac50d0303280c0cc1027c440eae102aa8b0ebd061558ac50f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25410 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25411 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 3, 0, 0, 3, 5, 5, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (30, 0x451bc5083fc40835ce9e0f3a785ce9e103a786040b8b0e30ace9ab40b2ff8f9bac317298c5ca73a6b0ce9e1e3a787c390a53a788ce9e263a7890e9e273d6004e9ac71027c040aa93a7894c5ac73a6b04e9ac9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25412 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 3, 5, 5, 4, 1] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25413 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25414 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 3, 0, 0, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25415 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 3, 0, 0, 3, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25416 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 3, 0, 0, 3, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25417 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 4, 0, 5, 3, 0, 0, 3, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (88, 0x512ee8788d7705d5144b7f512e0144b8e1e24a5c175c512e18898402260fc89841225b48896d1225b4c7896f705a4944b88512e2dc8a200e30c038c28225b3c78996705a4118bfd462ff88015220060880191705eb9b91846e16f5b028f6a2549a89531c13f0680ae514101a4b63513fa998abb462a619148b63258d849d45f258d74846512e3d44ff1102c4440f3d5594a56e936512e1d44fed596e9c59b3d5793c535d8212a66535d6d0ca74535d6c102e2440fee5594b54ad7a512e2544fee512e3144fef462fe918a99462751388460e30b038c2e0ca75d35d690b2ffc2ca9c4b701d229db462ffd18a9c46300118a9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25418 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 3, 0, 0, 3, 5, 5, 4, 1] 6 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (46, 0x8914d9c948b8acb85985368914d5a896386c6e8cc0b9050a0014281050a20c5cdd314334c5cde314338c5cdf31433e15abf856af8390a683c8e60f23a74c6c60327580c9d9d31bd7f0d05f4196512e3544ff046300d18aa40302800c0a91027b840eac7b50d1e1892512e2840aa72c3af0b103448a7ad18c0277c6f5d31c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25419 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 3, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25420 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 3, 0, 0, 3, 5, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (96, 0xb50ded65bac596e9965baa5793c2be3d1420fbe5d4614081d9020770ca742be3d2420eb65d464102e22c56928f25be3c972b319ac38c2aab4bf4329d6a56831083ab9226002cbfdb15a423c9968f2664f9ba4317286be3e297517cc5ca2af8f925d46231728e95a1a9225e165ba3ac69384ab46ac6934390a4ab4baea209b31788e9ef09317890f58003178963c9738f2668409eda25dbe3c970102a9a95a1b8f265e89800a260068aeb6316b06445a691168e445a49116e6445ba9116f6342828d0a0e3428f911696445bb8d0a12445c08d0a5e744fea013e6744fc9d14167c0b79f02ba7c0af9d14126c0a29751826403f97518e5439f9225e6340e08f25c6445488f2662340ea),
      (4, 0xb71a2d146f2451bcedc6a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25421 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 3, 0, 0, 3, 5, 5, 4, 1] 6 11 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (17, 0x14387050e201438903081700208bc14da7c0b9bf154ef05359f03967c0ba9f02eeef13ebbc4fee70eebbc502e70f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25422 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 3, 0, 0, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25423 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 3, 0, 0, 3, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0xca214b14cc3c5334714cd2c826b714cd4c5335b1ca76c533570c8c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25424 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 3, 0, 0, 3, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (38, 0xe204f380568dd137380567e0159b80fd2082db77852ede14ff78540dd390494ea4da3a1018b00062c0418a87062c0c18ecfd7155018b04063b435c555062a2760eadd7155b500b1d402f018b05d33ab74050d062a28acecdd0143f3c0e7cf03a33c0e9cd0293340a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25425 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 3, 0, 0, 3, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25426 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 3, 0, 0, 3, 5, 5, 4, 1] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25427 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 3, 5, 5, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25428 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25429 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25430 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25431 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25432 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 5, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25433 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 2, 0, 1, 3, 5, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25434 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 1, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25435 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 3, 5, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25436 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 3, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25437 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 3, 5, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25438 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 5, 5, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25439 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0635
