module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0900

private def images : List Nat := [
  0x120803328b8be50ac902011cc51e0600912a95af51984009105ceaf1288033a8d9c5267080454931ab6a98cd84038c25090e3008ca466b63804556633c5025308033a159a5423008c9be29a894401a157b669651440091093cf56008a9c4677a1931a6ae800cb2b0c2011544c5f2809c6011949a56c31002449757c4062004892daf888124114fa44ed044699b1c032caca008a9c4677a142200ce9b6a988086122157b5730088033a6d5a6202184874db55c6b0920402398a380c0122132b5ea042481008e628e011112abd6d3c44e3008a936b148a8c3008a849e912804652274cdc2400ceaccab8b0ce00910a95b2545359b0807184a338801224b6d62251804645e99d44a3008e9c535689c4019935a6341540664e254bd4680048954ad7a850019d599569626359b880508cd4c6747100a119b03204022a747b40e232934ac678d18a20048849e7338402326b4c68e0558454d1138c483008aa35f198906011947c66b942881008e628e25180464df14d4ce4080454e3468904019d56ae71121c601192a456022046756335b5950115388cef400c81008a9c5ed0300454e233bd00628801221279c04820467526b6808e30910955ab1200454aa77c58241804549b57c4483008c93eb15d5f193080408cb8be7461008119727c68c2010232c48200cca2e71789cc3008a9522903e326100811964038c2442556ae545100243a0d3808233a934adb000004545e33b50400910acced5b8803090e9b571a2046011526beb1200c2442af6cd6022046651f19ac023008a935f14900c3090e8566b009860115093d202204664971a390201150a9df26100243a153b66b408c022a0d9d5e401848751b38adf15ce8c3100240046011506cde912144019938d1e2410066496fac004408cc8bd73a8904019925c6af0110233a715d5a0208cca452b9b9af9560812cc0245f592880618486be359204b300938be8a201861204e01995995315008c3090eaae71120c022a4d7d62f6cab04096601002200cc8ad2f90086121d56ae717c6b25100c309001100664d698bdc2019959953150040332712a5ea202703091453da404dc61228a835c2ab0c02490a8d453618048214f98a8c30090429f414d860120853c029b0c02410a7d052618048214f1224a200d473228130c022ab27c50261804556127808e408cc92a912022c3091253ab115186011c854853019948952f500516180472152,
  0x2560811a4c72c48610067566b8808e408cc9522b1214401991a49ec3204022ab38bcce820402518a9466022aaf19da861902011538d1ec9c68a201c6120cc5100244dd0ac66022a8f19da8730699d20032cae6cab0409660104e51006656698c8158204663965a8a4a200d07312a1518401a5072404a38c244a0d5805592888741a7150c022a2d7a6601498401a0e5a642a3080341cb4894e3008c95229150803326b4c5f21514401a0e62448618045561278a04019d56ae690128c30912839601494401a0e624503008a936af4d22022a4f19da87c9b5820440197204102339955954261006742934c84a200cc7522933102011559c5f38808aa3c676a054200cc8ad2f91a04009125b5f433102011538beb160d33a380659586510024564f880ca200489c1af3304022a898be50349020128c53e809b8c242a0d2801371848541a5121860115593e22056082299279c110115278ced4004c200ce84d6933102011517caac9808aa44677a00461848742b3599881008a9c68f80aae30092531336468a201c61218651002456127804a200cc74e29120c022a0d9d5f17ae74618801204e9b0c02410aa0a7161804721541468c3008e42a42a4586011c854854930c02390a8090a200ccace2f1214401993a45f388d356380659404408ce9c56da8088119937c575]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 4, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x3053a01829d40a16fc050a850285c00040110041284010046)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 12 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x3833b01c19da0d159e068aa302c3dac161dcc090b22)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x3c25ca1c0f710e07ba0703dd4362cd21712110c892d85c3e442e2424170f930b89098644974362cd419125c0b87c905c28182e141c13002a0b84df04c02fc260180020ba10104a2054479c260182110f30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (53, 0x460f852307731183dac8814e6440a5321853a9003d68801db83f0f751e853e0e481d07241823920b71d11788e481c472417c3920721c905f8e482d07240e63920c01c905a8e482d86c47943623c61a908b8d88f1c6a42343521261a908d8d4849c6a42403623c81a908e0d484a06a423a3521291a90908d484786a425435212217853e8b07e606417b2300b221785300b07e9c54008c280b6813907489003044422aa20003c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0x2206748f42a1cc4150e610ced3087b39783b84bc1ec23520d12e858996c0204b0150657003f2a850a94c339ca618f0530c7228046e13c28549e14e44c0a512605379287cec8014b4490031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0xd81f40690fa13594a31a4aa50cd2292640f4e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (73, 0xa42f115fad2fa84c5a5765048bb27ec5e2c6e2f16375764e6e96361c5217882e6061d4262d4b72af4451a07a28d02914611e8a308e5aacb22cdc7452c6dfab0124a1908ab0c844d864226aae0b63569780ab4ab4154bc30a882cb52178929a0ae54262daa42ae35132e0284c56d14681a8a340e4f4208275a1a1362204991d594b1b7f255828d2a81f29228ec480d881c42f590a063a8f3a054695db229127910057c86044842818c20caa2d0055267f0d9f3f86c19fc3400fa15aa7b1a713c12e09d89b48ec4d9c7626cf3b13681d89b44ec4db47626db3a12e29c82c38e217b06e0245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7398b2b9cc5d9e852aee4340c721a05bb93db5d8b546f381c178acae248afe1dc8e3ce73138491473ba1c4c9ce628cec5a7d75b037a3d63d12451c8e871297398a2b911275c88938e2506c7016179d09724e84b947425cb3a12ea9d0975ce84bacdd2afc5d9416af163d5ba55f0d4317b6a18bcad565546422f6ad2f0d6f9f852a20b29ba55f4a43a0f6a18bd27a1045361692bb282e1905ed36c0b0d361e349560816c0a923580d30fe1ef07d0a613b13669d89b28ec4d967626cc5fad3a2ec9f7178b1e4d2606d6a18422cdc71464226ed260a169207ba646bed764fba320bc3430183b4044cd9c088c7f0f266605771d89b74e222f271116e3888b91c445d4e222f4ca35024b1adab28d405946a1ac9026c4301833180d218c06927f0ea8628a9f9b8091d861b36c10b04),
      (24, 0x84092442043de102451080fb4418783a0c3e560c1ef6fe0ae0821b8740c6a060215e0fe0a69390861a410f99203af08d112839077e3f0d441a05782fb2f007d977fbc56565f24ff6f658d7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x1110b968885cac3c2a121a170b0b0a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x11311f08988f0c4c478a2623cb13124b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (94, 0x23658633e2ef59218c946caf9a3658311b2c259f1562cf0d44e365805502960a814afcf0d23e3658792431979e1a8bab4ab2e48631532393a991c9dd3cd4ca9a361b4a1b04a4058146cb0aa3e73c14633578f9f41c9105c23658131f39dfa2162b491307236587cad351b5d940dc98a06e4863213b31849d98c82c0493284170c020b0c56977c2b4ab327c5df1412c3f9218cc490c64e76630d24318b9d98c9cd0d4753624993b31989a1a90cbc2c327c55993c35229e1a90cf0d4767663173902993e85c34d8b0fe686a44020b0d9913af4c009d92a371f2f0efa92260d4b03afe54053128015b5d940d498a07e48631f1b2bef8d960eac0492c04161602092d1787bcc6cb0ba3e73bb220a67901609c7cf9f63a82dd1b2c138c001fc5c29da283e85141f41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x1262828a105c2d78479c0415e202092fae06e9d6c2a1240585d5839dda21068d582c4ea80103530a36)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xb906e9504b0fa786a37711833b88c19570354eb81aa35c0d52ae06aa5703556b81b635c0db2b706ce57037464882e56c1c44ae06e8510b1628858af6c422bae06e95a832828858b3690d4a0105875889716c8048b670bd80105795885b0ac802036216c39787c9491306ec27ed3560afba2162ad10b14a8858a9442c53aa003451088e6ac162154007e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8305c2e242b6f1216fa460a84c48533e242a0f0c14f1843345bb1d3cdeca04af0616d7830b5bc18565d8e93eec749d82273ac113f7e08a0a2f061777830babc185c5e0c2e6f0616f7830adbc185f5e0c2f6f06179783078bc183bde0c1daf06105783081bc183fde0c202f060fd763a49bb1d245d8e91f044fc77830b4bc1859de0c2c6f061657830b0bc1855e00cf16f060eb783074bc1839de0c1f6f060f978307abc183dde0c1e6f045b37822d8bc116bde08b7af045bb7822dbbc116e5e08b6af045997822cbbc1164de08b2af045917822c5bb11fbdd88fdaec47eb7623f9bd94145f8b076fc57df7d318fbd940fde0848af04243782120bc10955e084a6f0424f782128bc10935e0847af0423b78211bbc108e5e0846af0422f7623c8bb11e3dd88f1aec479574256c),
      (19, 0x3836801c1a020e0d84c6870be3439741c1e4e0e0ea9c687a1e343d881c1db20e0f580707bce343d871a1dc20e0f678405cb4202d12a052bd8a1a73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 7 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 5, 5, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0900
