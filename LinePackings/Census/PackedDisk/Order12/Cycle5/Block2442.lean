module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2442

private def images : List Nat := [
  0xb32ae1a66034165644804ceca119d5010d092856ab50f1215281817a308ea324a3c6e0121e593d026d6c401a0ba3d026de4401a0b010ce92854b410d658804c68e309521011271a0aa5da5849026d6c4019cb951026de04019cb550807de4c30910558807d24c3091095d027d1503008c64ed1011433be88011d7408d3aae0dbbd026d64401a0b5444861017a48cea3c0492056530d0758804cd9030954a480482056530ce658808d14e30912bc9026d604019cb7d1026de4401a0b7dc808d1481199313ad3019854c68a7dc80ac94c309108dc807d14c309128b080bd14e309128a84861017a48ce7d00492056530d0142d5019c55a66ca284861017940cebc80482054530cea280492056638d015d123008d7c554159103008dabd52341d6408159b08a12254200cf6ae179baf01aea0321a5011d6408d36560b33a172004bab51212212200cda2dd712912200cfa361712217200cd92dd59500482056530ce2299640813a38d0010d0a28567490d12154818179308e638804ced0309540308a71857a491075404bc0d362848740804d59230956010c2aba165224d5304871017a48d05500492056638d00284861015940ce0480482054530ce530808da8e30912a49027d9503008c9b2ee1a6a034165b30808d14e309123418e100899d95433996100898d15294102bd14e3008c5504861017940ce122d0019c55ce8ca3080bc94e3091034596100897d152355d62004b6c112a01448de6673123a8d89859c79a88033a162004b6c91412212200cd5ddd5546d3011871a6ae9280482054b30ceb4e8c1a6260114fa2af1011871a66ea2ad1011871a66e74c04bc0cca2848a3c049204ab30d095c048204aa30ce756cc1a666011518a84861014b48ce8a84861014bc8ce5d6ce1a6660119133993100898d954a284861012b40ce33a172004b6c914552d1011871a66ea28049204cb38d0a284861012bc0ce5504861012bc0ce9da8c1a6260114fbce8c1a6260114f9d6cc1a6260114f04e8c1a6260114faaece1a666011910308a71854bc9108aaf3011871a6ae8aad3011871a6ae7d0049204ab30d0bc8048204aa30ce032d3119c92aeb0048048204aa30ceb48048204aa30ce950048204ab30ceabacc1a6660115153c0492057a30d0120c0bc1d45119312080ac956719915480482057a30ce7a80492057a30d01ca8c4c6c4019cb33a16009056d64a64697011433be485484861017ac0ce13a96019854c64a8aab23bee0121a57ca8a3c6c20118992ab03bee0121a59280482057a30ceb424a3be8201189bc24a3be82011890308a71857ac9100280482055930cebaa703bea0121a5,
  0xb38804cd9030954ab804bc0d36284812257200cf6ae15a21428d9923008eaba69011833c6cab3a69011833c68a742a9011833ceca12217200cd5d5d3121563008f8cd95201f69aa28a34e35444861016a48ce01257309117d5ab102ef9228a89da585404bc8ce62848838d261017a204a95d428d1883008e6284871016a48d003aab11a092b6f200ac861150951e7b3269011c71aeb05304871016a48d00308a71856a49109b2a9011c71aef00584a7c8c4651118a84861016a48ce102f5819cc9a565142ab019c54cecc0284861014940ce102f3819cc4d565a58049204a638d0b284861014940ce12912200cf6de15011d4408cc9da0b48d9585dc79a8802018e9aaa685d23202ac8aa6675d235584861014940ceaba065de440090d011cc408d3ade0b12212200cdbadd5b3a065d6440090d011cc408d3ada0b03291011433be48012cc119c98d26b756065de440090d75a065d6440090d1024871a0ab51a5b3291011433be48a32f1011433be48]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 6, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 5, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 3, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 5, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 5, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 3, 0, 6, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 5, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 5, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 3, 0, 6, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 3, 0, 6, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 3, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x9e69)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 3, 0, 6, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x129aed129aa5119612069ee20f968d1014090f96a80e9aaf0e9aae0e9ab00e9aad0e9acd0e9ace0e9acc0e9aca0e9acb05967b05967805967a0596790d068a05967c0c99020c93dc0596a30593330b140e0b147c0b148c0b14270593d90596a10a49890593da0596a205933209068d07220308a21a0722040593db069ec7069ec9069ec8069ecb069ec6069eca0593de041ecf031ed00208ab0180d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2e9baf2e9bae2e9bbc2e9bb92e9bbb2e9bba2d938e2d938b2d938c2d93842d938d2d93831bb6c01ab6c51ab6c71ab6cb2c9bbf2c9bb82c9bc02c9bca2c9bc12c9bc22b36c02a36cb2a36c72a36c52b36a82a36b024bcdd29bcde281a1e22297624bd772726f5269a2025ca1625ca7825ca4e22294a24bd75224b8e22298424bd762326fb1788bd07477622290a21938e21938d21938c21938421938b2193832193912093821f97321c090f1e80e51dbcdd1c08bd1bb6a81ab6b0199bca199bc2199bbf199bc1199bc0199bb8199bc914973118938a14973018939114973215938217890f1680e5149735159389149733149734159388149504139bc6139bbc139bc4139bc5139bba139bbb139baf139bb4139bc3139bb9139bae139bb3139bc9),
      (31, 0x1f950432938a1f97311f9730281a20269a1e25cb8e224a4e224a78224a1631a6f530a6fb1dbd771dbd761dbd7526a97625a98425a94a2093892093881f97351f97341f97332f477625a90a2e9bc62e9bc32e9bc52e9bb42e9bc42e9bb3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x34addf0a273333944334b0753393ba3a1276399274382ada382ad9382ad837420b0a270536a8b6352c4213ae6634ae6313ae650a27100a27390a26de339404)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 6, 6, 4, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x13ae620f931b0f93380f92e40a27363394990a26db3395eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 6, 6, 4, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 3, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 6, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (94, 0x5f31775197a15e27355d94c55e27345d94c45e27365d94993d280e3d28013d28025cbd035197973d4b4a3d49fb3d290451965c5b8c3c5a8716593b05593aff5843fe57631156ab224adf703d4ad53d4bdd3d4b283d499c3d27833d2a3855a4fc55a4fa5432ec5368a94b4e1b522e234ada563d4adb3d4be13d4b2a3d49a23d27523d278c3d2a3c5194bf3d4bc93d4bca3d287a5196513d288251965950f6184dca664b4e194fd44c4ed3324c091c4dca594c08ce4b4e1a4b4e1d4ada55495b33485ac1485ab54859a547bdb447bd3047bd6046023c458104421c98448cfc421c96421c99418c56431151421c8e421c93421c97431155421c8d421c923d288f418c4b401ca2401ca33f149e3e0f653d27f33d2a743c1f903b874c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x61373c609c9b613740628b09613737609c9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (54, 0x609d3c609d40609d30609d2b6615e7679940679948609d26689221638b01648631609d42609d326799265198235d966b5197fe5197ff5d95ce5d95cf5198125d95b45198115198085198095d95a16615e56615e65198255198265d95dd5d95b85d95a55d95e05198245d965e6507ef5d96655198225198215d96665d96644581164581145d95eb5198285198275d95ec458117648748648749638c48638c49638c4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (8, 0x4223ea485aa7485aa84c08bb4c08b64c08b84b4d9d47bd35)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x6d36ef6d36f2702f9784268b7be74f485ab8823350834a85834a8482334e8122524223cd4223cc3d4a038022457f22664223f64223f74223f526a90a422fb9702fa27e64cb7dd1f87cd1f97be6be485996593b267be6b83d499e3d49f73f14997a98e37999a47a98e47999a57999a37a98e27999a27999a17999a077c5d578c65577c5d36bd3af7625457592187492837592177492827492817388c2710f2972893a710f2a710f6d701c9c422fb86fb2476e98e66d37496c9c9d4b4e355e28766bc9fd6bc9fc5e287c47bdbe6a97a0698c505e2886)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 6 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x6136bb6136be6136c18b269d6136a96136ae5cbcf84235d95cbcf35cbcf55f30f35e26da5e26d95e26db5cbcf65cbcf45cbcf93d4b473d28fc8b4a8d3d2903593b038ab30f7be7483d4bdc3d4b273d2a3755a4fd892e08884a833d4be0884a823d2a3b3d28793d28817be74c7cd2ab4c090646022e884a80884a814c090846022f6507f53d4b4d3d290726a90b87ae3f422fbe702f9f702fa73d2a3e3d288d8022494223d74c090a8601c5401ca43f149f3d2a73859e8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (95, 0xa638b3ac69339c5bc88234278c4bbdab68657dd1ff7cd1f7aa73bf9c5b5326a9849168f78c4b9ca1536a78c6537cd28fa1536c762510a94da76fafb92828eaa6381aa63831a637eaa8ac49a637cba637e6a79deb2828e8a63816a6382da521f12829798c29e38c29fa8c29c18c2a09a41b4e9aefdaa356a59aefd9a2ecdea15370a1536fa15371a2ecaea15372922ab49838aca0439ba043909f8e868c4c248c2ac526a98587ae2d9168978c4c1e9eaab19de7337cd2a79b095495025f9c5bb49b09309aefd69960fc9837bb9837b79837bd93be3792283e97b2b292284193be3a92282d960f3095024c93be3b92285194a63393be3892284f8c29a926a8ef26a8ec352c3c91688490a1eb8f44ee8e40e58c4c1f8e392e8d1dee8c2ab5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (42, 0xaf4e32519653b0ca0151965b418c543d2885418c4daf4d3caf4db6af4d9c3d280f593b01ae42234adf723d4ad63d499d3d278455a4c74b4e1c522b184ada573d4adc3d49a33d27533d278d5194c051965251965a26a8ac448cfe352afcad5ef5418c574311523d4ae43d4be33d4b2c4311563d27973d2a403d2890418c4c)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2442
