module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0859

private def images : List Nat := [
  0x34a8a200506a1e2019b44488e82c4024688519cc9b234011333bd4203e40226276a8428d0065cd2f610023468a221cc988047d6483315135188100917aa524c4046506b71a60226347094c38a4a61804abd311366033a2baa4866504022a717a0cc90804546af454044ce0e12987152660118f8a562654c023a334ae62436ae8008a399b2009107d1443518810091929ec50a8e20248340ce62840256698890a71804951911220e200d26aea67218400ab054a698808ca1dea11a0e92040ab08a355d04081361142941c401a8d5a648135f5810065c8808be8c408cb141cc200d2aad34509f192080334cd9804aabe292026d11a15595e812e6033a898b086ac080121af92852538c02452ca1a542004a6be2915664019cb4c58285480339699b04d980d0a2d2e219941008a8be48346820114f6c91371a8c20208128d1a0804625f254542ab880920cd152260118f4cd6264cc023a29aae602468e6090a399b4009127c54461a040090eac94242a903024c23854545c6049844890a71804a45931410c300957aa42a29c601251624ce82880155a8909106100692dd53424a200556a1e6a414400a6d43c52830803516e4814293080820ce341d550812611228228e3024a23004556061324878131011921adc613a84019898c9428d0803312f9280b988cea15b040910200ce5ce8c13a840198b9c532509f5820803364a1518404106719cc408048d15233a401220da288f50ab282080335868100243a9250a13200ce5d52c7324022a878a050129c60111464c4aa98046466970ab10198f5cd2413a603322baa495129c601112646866284023a69889d2019944c544331ca20055822424398401a155cc0c8008a91de811a91009536bd2414640332897a8957c004548ed4094404e34620467496c342ae1a480342801224d7a89150a8c202483384a998046453570a71019d45a5841426033a8b4b09033102011d4549947a040244ea901f0011523b5028be80226676a840612b030a4a43e299808ea8d6d33133011d41ae068a660232835b8c674080121b5929319008ca1dea13a06a30809204a1214e300909328c8c804550ef40a8c8008a91de810244a30c28290e94582451477100272186012b054848538c024a2ca51f0011523b5028be4022a876a0406128e30a4a44260256061314878a90019924bd44000937184c5220e012b03098a44a60255c61314884c04a38c262910,
  0x24424a202ae33006256481398a88086acd427410d228159b1c811a0a60a8e20248342299008ca1dea1524f2004869e2a9a6a0232235b8ca90a8c2020833802256067214c980449d5c642991228138d188119c021ab374142436af9008989daa11a12200486d5ea8a84fac904019a683a881024c2298a146744100679a0ea28409248c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 4, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x20a57010565c04240e0a13300509960284bfc1425f80a12f4020a3e01052b404244a02122400090d808481800240400121e000901800487c001cec000e7300073b82022f00c01280415710007d10083ebc001f36000f9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x4ceda03890c41c48630f9c27871216834902a180a320baa1305426dc181cf01021590810ac0407f68203fb20e22510710720303988181cea13431e0813da8409ed01c5c520c0f4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 0, 5, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x56d28022816d14b54289d7eb04eb0862526221140f108a06a8450686218258)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 0, 5, 5, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0x172a6d0b953645caa542c12ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 3, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 4, 3, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 4, 3, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 4, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 4, 0, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xc0e570607358302690181e6e0c0e6c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 3, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 3, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 4, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 3, 0, 4, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2db1cd9a0d53438795c1c3cab2f287599c9598caafd6632f1a0e1e56838a7a03894481c4a23301e5617588c0bca1d45d63972eb1179587fdc78ca341c3caa1f9ab616d11b4b03e983c651c1e32919607cc4ac3f5e342a1d1a15a60f19474aab4f6133b760e243087cdfe03890b21c48570e242c071215878b01a363b1c292a559402fe49e43c44c16a8060d2112812302042aa1021530810aa040855c2042ac101fd6210a2e8407f54203fb0101fd7071128038893c84298a0e20e324aa450e0de5878b0143001c72304810c0065c883f3a4214e40e174a870f6dc78b4f040578a1b1e838fcae54385d283c5a6e1da0328e0e54470697c363a8a1a15df0409f0c204f840e2e2e1913500c89a903895e413438f0813d88409ebc204f601027b30813d9038b8a01c5c4e300283),
      (5, 0x1c4a260e251287128881c53d20e29e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 6, 3, 0, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (71, 0x2b18f595889ecb52bc0599cc0ac552bd5c70b8ac3ba61e2d30aa943b1507cd03c5a541e2d298ed01355073a4a6205c4c9284a96059140d1a4a2814f503469a7c96413a91a49b18fa4c929c25c9a7c4eb4c29550ec060b6089d945926906832269f1913552458f592289ec8f0e5b14b667a34f2b852da48296cb2352c3ea2cf9a11673a488404d13ad2989d69501834b887413e429ccf09d94210488d62765094002bc89d6018fcadcc7d19a63d25679e415a8f20aca760e5b3a049f9cc5b04e634b8731a41398d1b9a0af00e07302252618370fc39b88130dad17a6a5991)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 3, 0, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0x6a3667bb561f5a8d964d46d24301e573b89861dab322eb68bd7490263a47e1c78ca2ce648341e32840f19425c8827c5b446b711ccf385b80940d39ee16dc75034e726c6461324a58df26446ea48236826e1b249fe9726aa14b6b9b51b4a478c8c62765df13b231b58d3c5a8dae63c65df489dd334952bda270b815093f641284b2094e19c91a42b68d315b46913c81718631f44c259066c0a7b2a059018346e0c1a4164129631893fc56d39ec4490415b4e730c6461801370bd6e025f13222f5b71d76adccb94acf1e2c0320015956c334c80056a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 3, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 4, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x52d49c296a171e323809d79d04ebb3e275d99849b5e41db5cc78cbc83c65ee1a1734b2094ac56d2282b691315b4759084fe57adbdebd6dab5eb6c209d7a1c644d52296a4614b5091a9622d0e827a275e7213af3989d76784eb04e25262536b45e1a9665cd4b336296adc13ae0dc1db5dc52d5ae6e200b2eb1170f191cc78cbe50425421140f0b51bd75a8dec842148b81be36b51be25a8df19007f991913533fd1c80450684d470776a384008609c85ca9ac7a3d8a172a6c0b9535dfa9e4e2e55297d279aa81a719f0ab6a3f23206ea48199c84d15877463f21857c2a97281a3313a91a03f23737b0289bd05a61e45168f032c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 4, 0, 5, 5, 2, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x15b45a0ada2c456d1642b68b08718e4438c70e42e31b1e4fdb8d40ad471be15904a102b68c58a2bea13c816a3502af1457fb8bac6389d62784eb13a2759aa8c9a0f8c89a7628b1571758c613ac4d89d62704eb13027589913ac4d22cf9944eb3451458a313abfc09d5fe44eafa02757d113abe69f95b944eaf9c2757f613abe789d5fdcd057770a5465852a31c2951905ca90c2e548789a792444b4161c63d81a48110d240b069206034902e4f21e10d240a069204c2ea84a44214f2210a691085382042be1021610810b01107f44883f9e441fd0080fee0407f78203fba441f9e220fd09107e7c883f404427ad2213d60409f04884f5c4427a82213d31109e9c204f7c1027c00813df8ada2aa18e22c27587f13abf589d5efa14a8cc1a48122210a81107f48883f444427a9),
      (3, 0x34952b644cb6e2b68b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 5, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 0, 5, 5, 2, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 0, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 3, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 3, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 4, 0, 5, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 4, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 5, 5, 2, 1] 4 9 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1240953)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g34399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 4, 4, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0859
