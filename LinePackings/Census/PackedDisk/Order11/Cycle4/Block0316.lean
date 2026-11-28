module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0316

private def images : List Nat := [
  0x43c50302a45cdaa249948812e30944ab251025c611a007309548d726440e30aa82ae747818614d055c69331002621ea8900a732b038d3222aac9440971851601c6155055cd8493a910256614890651e04acc235582011ca9220855212788ad3019331002a21ea8d1807185341571140085124c3bea0910c24320b7524aa220f115a6040127552419d8a754c4009888aa70699020488aa3dcc040c2aa0ab9818071853415713381040aaa2b66ea898604c898ad52a008c145c642a8c011c29c0c8008cc740959a90063846812b242812a08cc245c853a15011869a84834104009ca9b2a03098453a69ac048055c682cad91810509049518e0088e331155c2424020e349656d0062204a749b0a100e12986a491020182548d5821d2451d0688ab300041494863cf1a314e01202ac8c88384c302a44cd602098a43a279d0ce04d84aa46b83a82618132262b20182548d57a20e819020488aa3450a80ce44d8450112741a22acc00220e9b4455980244080329d4648024308a3526e8004651188a3e5001146121909ba8012080329d16480a9008c145c64004a3008864dd003a68834c55080270208255476cc00608ce24e0850a4801150a30ce8224eab44559802720c02515164cd46080472a48819cc100905511203282338938214603a50a89a542852400d0555c460a50019c8ab08a12240341557118e999020548a8360e32040a91526d1c2618132262b149040194e8b2828388032194549401328824cee8080a92286795b01281041a4d2be9574d10698aa100488100653a6ca09009289061df5a3a68834c5508003098453a299d26eaa20d31542000827190c82e74149460110caba1075512698aa100504180472a6cab8c0ab09048d72121460120c9baae80986054899ad12138c0811756a2027181522e6d01813611c91ae007098604c898ac0a6008e14e064080884a866956e754c810204549a0719020408a934408225523cea6205201150a30ce2014244995819c023102351d054a123204071154680921198aa39100118233954822424388034194549429008c451c68100a3091274594202061214ea3248128c02419375480608ce55208900483008e545931290401a4e8b28023102329d584a907224d31542000cc1008e5491000a00339136114403102329d584880518486426ea00064080e22a0d121ea2024665220240c2429d464a331b28e498045004e200c864950,
  0x22b2741a22acc044a8e8344559808849d5688ab3011583a6d1156601802a308e52633532802385381906009cc241499d5d59a20d31542008c0941c8595b4819c810244551b0120803498f550440514c444ef930047185442e715008811a4e6c2a2448045428c33a1243aad115660404871812232ab619c400a8892a30339020548a9344035144431f2808068208e536b3855c8934c5508020190a2418f95406710026224a880047184c42e7123e4ca44095984f01208154cb9b5e2428809199489840aba0c4157355240230517191012144054cc93d80251c6989105c0047205532e6d5009040a466d5f012144048cca3c4a418048326ea890e3009454991331c20120aa2246650402395244050900ce4558450a90019c89b08a33a840098892a2e012903304892cc88100272a8c989d0200c865152341c400988a2a6282080329d365048510066426ea008a7184c442930114c30a4875222548c022194740488180472a8c9a8486101233a910090a20206649e878a060488bab4062204a83db2a19c092050515b5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12640 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 3, 2, 1, 0, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12641 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12642 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12643 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 1, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12644 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 1, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12645 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 1, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12646 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 3, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12647 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12648 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 1, 0, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12649 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12650 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 3, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12651 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12652 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12653 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12654 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12655 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0xc2b80061552030ada81029a8064674000045)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12656 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12657 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12658 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12659 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12660 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12661 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12662 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12663 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12664 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (29, 0x3115b3170aa80b856a85a19e024134b1513798a42e085216f427121f0b2d3d8903dd846ca3a200a7f0e8d3f0782b883c17041d3a080d965b864010c2cb4e0150ee909c0bb8400a2c1c02bc0d2a630687b78283ec014554408913b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12665 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12666 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4c011ea6008f92c0462945e3849998217605602a54c0902ca023af1913606cd1c54fa8c05944582c98ec1d45120b0a8707e41a011f210241106014c8113b93513551f89790fc4bde7e26633f13309148174fc4bca4520a23f12f81f89990fc4cc46c254c3612aa9f899948a3f207d0b233c182d9e8a26cf060b87840c93b8d469148284eafda8727134380ec31b9da7c9b02f26c25543513541a89ab0d44c26691f6526c0e21996a809b038649570732091c981bad4c6f83a4d81c524aaf9914826cc0de265f68bf2ec0ab16900e0b0aff65781552aad1e9148168a702ae5059af26c0b213606c88ebd2c4f595e26c0d892c46708ebf844955f2239fc0914817083029e45209d22904f90e055083028e3f051a1e80d48ec1d4070326c3625901b12ce8d8966c6804b43318fa),
      (61, 0xac25ae5612d7ab096c0fc4ada7e256e3f12b79f895c0fc4ae27e25725d92b6ae5c5396e51eab525af2ec0a12c9642160e29cae5911572c8c2b09695584b4ca720fd5612d3ab096a0fc4ab4a1201c3f12ad9f8957542403a7e255e3f12ae1f8957d423ecc58199d2c1bf428d52614e41f0ab5ce454be6f160e10546a92ea720fa52bad714e051146a92aa120184f3890a709a10fc4d366a260735130311c6a44fc4c0a7e26033f13021f89818fc4c0e784be14d0d489e10328dcee546a2604)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12667 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12668 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0xce81586043c5906056146a92ccd202320c0af8d89a986c4c20cb5a9f65ad3e32d69ed96b4e0cb5a9565ad38b25cab592e590c61ef0320ad99dc3ec0ee1f5ac515ce61853fa6869f8f451389a1a7d380eb59c9c4bcd44d34bf83de332d4fa517f2cc82474c083db6041ed3020f757f0f1a943fb75eb19c93d657c962336340255)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12669 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12670 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (94, 0x1c04280f32c657011a63b08584f06078d2224169120e3912629c04282e021437196343808d35c0469ecb59d765ace63488901a44836c971fb78be893488909a4483af17d157010a135cd085ae897ed448d67011a731456f1de1cc4ef0e537610afbac3091c658d67e16e53f0b7a1f85b90fc2dcc7e16f33f0b7a9f85ba0fc2dec7e16e7748474ba423a9d211d8e908eb7484741e0c0f5cc5186d224187234bb9c07615c8d2b2e32c697196353808d289b04386659d726c10eb61ecc1a4482e4d821e6c3d98b69a318b0afa8da68c7691284369a315b4d19084097f6d346937961649b0406475dbc27acbfb703adda44a12d225076d3469b69a32da44832d2241a26c102369a351b0f664d001c46ba25eb512349a891a8d448da6a246c3512375a44a70d00205)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12671 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (76, 0x8040e1b020f720b15eece81566043c63fe2b9dae8978cb5aa065ad4b325cae9ae6840d744be7e8726bf43939fa1c7278303b7234b938cb19e04bc890081c426c10f9360881b4d17eda68c06d346091d75709b040ada68cd26c10335d12eda89198d448ce7b0ff93d87fbdf61c66f61ff37b0ff83d87fd5ec3fe8f41f4751aa393d88611ff15d2d744ba6b9a0fbf438adf61c3cfd0e2c7e87103ec3834b06f2ea3547351aa38bd88609b4d17cf9552e7b10c2b69a331ae8972d448d07b11b9a1023fdc03f84ec1fde628ae7b488369c03f86e01fc569106cb48836dc03f88ef0e75760fee3400651e83e8cef0e66)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12672 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12673 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12674 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (58, 0x2581961263061979bedcbc6636681909340cc29c107acc952426eb3ad3759cb979bf54bc667e10b9d12f37dd978cc7cb032526212073109329a0667cc9526e5e6fef31093f98848e4bc66c658196b2c0cdb9316c3cace8aa5214fd0b0ba0931831490a286485145221b65841ecb4806a222e60c11f28a08e2b7546e0e6a3024789458fd842e8f42173d2107b111740cc8a201d44a1d9210ba31101acf87055ec21749610ba370d59568587e2420f652107b0106005d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12675 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x27a17f93f09329e8602cf430be7a18393a12bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12676 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12677 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12678 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12679 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (49, 0x16e25b4b812c35b896d6d84b0f6a2548ab8d41da49c76b04e3f677210b296e45609c86c702876141d8af2041560e44ab816bb58272cad0e4e560e46aae36075515bda795a6548991ea44c8d522648a91324ca4298a1616ad26305d92144f490a27e4436cd513ef0a3c0bc4887638dce2a74f2b4ba795a5530e84d28b3394a5b18a3c0e15203aae8f0361445f9686aca92383c628605b14003ab)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0316
