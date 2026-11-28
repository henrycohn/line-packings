module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0211

private def images : List Nat := [
  0x1015432251795ae35604009686ca06920801354fa114064654339235b469856677100b1b649ac1e6011c69b04022d31a00868558e44963010ce9b28882c620224e3428d2adc69b04022551a55634ba713b0801224a3008f6468eac0cb2010264d8674c4022d31a38d0608045a674019cc1008b4c642441c4019ab9d15490984020ce8880645152834af100d0a224e595a01228c22a4f3c6067488012d0da45237b2b33a88002c6974e276100a20191950ce48dab1a61599dc400048911546bcf1332ae2004b44242441c40196c9d00233944642a99bab03308040953aa46f64a075101148deca48ea202891bd9281d4404d634ba913b08013a083008d54a8c33a620112a8d2a91bd9191d44045634ba743b08071a0c1008954e8958e2e9d0ec202291bd93a1d44000ce608044aa322480c8aa867247413da0348ab4c1c09d446825656890f680d22aeb0042ab119a92be42a3da0348ab4c26c509c4020d0a81548919379c69201d55327048ce683982011699d048a28c023d91999d3608045a63448e6e5d60c200d31c589ab9440184883880335759900c9d15172467342482004d53e8e042aa2324919c0223a46832a95818a1388041a13341cc1008955246745820112aa48ce9b04022551a01d3a88d04acad731428100834aa0342a474dab1a5c08548c9ad233d00e991915a46765142710083426282146011eca4c0e6120612912aa9941388041a13639428100834ab51cdcb4c18401aa74ba3362c801028c238c252213754048184a449b59808e309488340e012061291268260238c25220d202935322e48cf5700903094893674011c6129106ba80240c25224dacc048184a43da4032461214ea44487508032d928008a8204663a93a3d239c58a200d27a471a314401a8a202127b1233c6af3b64a490027d5a78494920046408109514f694748a5f262cc020e8f4c24c59804320407424aa34b0011481198ea4c488540451df2645e91ce8c51006828809d5ec48cf05101593d8919d4c202548b9233a848810066ba928090e200cb6524ea34f09292400804540c2435d49368f3c24a49002ac9a7741492004663a820112a8c9402310233a13ab1440469243ce38008a408cc74eaa12204019ae9d0023314443a13ad64f3b60a490020008a408cc74660121c40196c94140230467267580eaf4c24c598049999410089541c261811a494f495c2440c0229949818614a9172ca9,
  0x246b84eae69804]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0xb1a5004846880c95f00c3ea2061f3200052e0142378064afe000a5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x2121970b864b8a066284c124a2608e51090d908486cc2e193228198813048b0848e1c5033062609241091cf8848e804247422819810c9512864a8b8286fc4192a200b864d05066582e196e1419ad13048b8982454602d3830169b1984d10a868f4602d583016a9180b550c05aac5c14382a1a4c1605210a8691c1800042120040b864c0a066304c1246251f58128fab87c7d3444143a0c000910900808480443e3e9c1f1f4f0f8fa807c7d443844ec1b5ce90c9510864a8bc3254581437df0c950f05c326c2833221419a309855c8447fe01e00b20c0005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x4c12783908d21e19bd8d4330c6a190a1419951d848609824607211a826093b1b179e8d8ae586a1988350c860a0cc809824506a19a0350c87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 7 78 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x9218e24a08db25047792431d09411a64a08c224863992823689218f22e0a161705158b828b88c2d76441693220b4a10828a88241704120ba20905d8fc7e187e3f103f1f87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 2, 3, 1, 1, 0] 7 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x4c08f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 2, 3, 1, 1, 0] 6 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 2, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 2, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 2, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x5e16702e092f15059fca82cde5a00e92a0ae416803dcb0018454168029090a15059c4ac20185014fc2a0ae49483e50a02b044e133f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x7e3bbd3f1ddf1f0e420f477e2794ac23b46c61d20d68dd0e4e6e872a391d8d1c0d6bce06b606e872c36a1161a85650d0e16e638b123346c81922cb4c71640600f4d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (33, 0x964d144a2b01a4ce1a120aade8e7a9a473d469c86f70e030da70186e473d48a307c00d42a0c686f82323d4b19a3520c8f53a638b26300731a289a151059006e866e43c0cb9ba19b4d42a086a1508350e5ca114d6cd0df0684535a3346a3a11392106f17a800836)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x7c347a503e4f26a260d3e3e267a3a5d4e3eaa1da34f13513089984fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x531732a91f4e94c5ccca35cd553173228cf5e948fa78a35cd6519ebd9a852a0d42a066a1591)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5e04ba31c87817812e4b857e46e0b8b3695fa57812e6b857e372c7013099f69b4afcee58e03300d1f2f825455413a6e255105504e82a827516412e2b057bf350e5c2a82745c0ac38ac5846562c152a82749bc0a6cbc098b63902b2f0262570afccdc26156d2bf42f0262970afcad9837b6b99bfb29bd61982606d540885504f42c15f095413ca6a15075504f4ac8262160af866a1cb75504f334c848da0141eac581b562c24ab160b55413cece05685e04c01f09c30fc777e7c39096609781e8efc8f29582ca6f7d64aef9af025818e4feabc095e5c2bf0310408158b06abc095f5c2befb060fd184cf8aac581d60c1fb18069b57c129abc09615d04a72e15f856e1b10aa09c45a16edaa8270554138ab20957582bde9a87529541384ae4584562c20ab16095541386a803d8),
      (13, 0x7c347b742bef3a15f753e3e287a3a5e6537bcb29be0594def6ca6f735e04d42515811ce7028905570)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 2, 0, 2, 0, 2, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x3e0b8e1d474beac38967b433a3da19995870f6f686707b4331bda198202774ef82e4a792ab8ab0e245ed0ce6f68665561c3c3da19bded0cc4fe844c7e9062bf48319f05cb2fb81887c172a3e0b945ed0cd2ac38847b4338bb11451d45b54f82e49751df9ab0e21ded0ce4f68664561c383060fd5ed0cc2f6865f751d2d99a34f5eae794f2556d3346a31ba19b1e0e36eee594a76320e3a8efbccd1b1a6e8726)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0211
