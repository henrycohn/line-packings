module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1983

private def images : List Nat := [
  0x12080352ec8be4a0110234eae5b6f00110235a6c8aeae1208034aeca3e0a121440328674ef101248142a672eed74ef46008612151abe169100a61848abe179100a6184883e57a100a618486188014ae883e8a120c024aea7c68c7c657a100a6184810248251ea89db703e159100a61848120c024aea83e8cabe568100a408cc1208034acc7d60a01102346ec5ce8e855f79100a408cc33880142c86d64a12144032c6756710128814ae682daf01248142e67556d93e37a100a408cc7188014ae86d62a6188014ae8855ea90a0603ae46552b128c0246ec4ceae3304024aca7d60861880152e893e2a8a6979900c7184a120c0252ea7c66cadd3370086129910188014aa86be2a120c0252ea93e2cb8206149a8a3cab05048936ef2ae0680246151a8b3cabb0206149a8a3cab00206149a8a3cab120c024aea7d62c0094445df2ab4f103e359100a408cc3408014ae86be8a4c6f59900c508cebc13570086129931408035eae5a66c33040252ea8be48128c025a6c8a6ae9baf460086121514c6b3b100c508ce5098403aa685d33011c6142e8935751540674ecb4c5841580464eb14adc6b0288149a682cafb098403aa682d330098403aa682d338be979100a408ccabe379100a408cc0118613aa885d738be77a100a408cc120c024aea855ec01046856eb6be48bd6698900c508ce01048856cd5cdc60080674e8b4c584056698900c508ce0080464eb14adc69a6f570086129910104895eaf6ae0601046756f35b608026757008612991002698900c508ce0104674eebab6089c6f5600861214f2004885e6daadc61208034aac8ddea0110234eee5d5b0bc6557900a408cc0104664ed15d5c88ce977900a408cc8ceb77900a408cc1200455e4f8d1869c6977900a408cc046557900a408cc200c245e706d56e010466468b9d9c86ced57a04a200d08d2d36a04a200ce200c24522eb4d6c12080352ec9c5ea01102356f05b5f21208034aeca45ea33840242aa95da81288035a2eacd2caa6767008612991bd53370086129919c6f4600861214f5088035a6eaa62c010c245eb06ae6e008803566e5a62c010c245a6eaae2cba6b38900c508ce718024564dbc5448184024aeaa3da8808c025aac9a56e12804646c99d5c61200455e8f8cd860184024aaa8bda8026b38900c508ce008c02526c8a56e120045564fbc586046b2600861214f3400245e4d7d1443384024aaa8dda84de7570086129919a6b78900c508ce14006756cb4cd84aa6d38900c508ce1280464ed14d5c64d6767008612991010c245eb27b5700110235aae9adb0055337008612991bc6b2600861214f8cef4600861214f,
  0x101062494cb468f50a8803086859d32028c1290685a4f611c054ec245227302022398aa5e69102062214c9de8f010ce609554ced1101062298eaced1201c61314895e91008c44424aa3eed00904341ccb4eab01142732c685669301d0111486de9323940832a695d232314075a6685523102082198a7de931010a219cc8ced5010c263acaa4669019c41410aa5e4d00a44321cc8deab10148311d06d6d3011c05328244a270128c028468490f6dcb593d103004a001c6111486d6510104cb19d48a66b02a4203086851c90004471a0c9a6ab001420308684dc901276708c855191122977900a940cc90177808c8231d5982f4708c822991b8a74600c4441cb582b7808c8231d398ab6600c4441cb00a74600c4441cb982f5708c822991a0a76600c4441cb012b78984c5490e202b6809066494f012f5708c892991012b77a052530d012a7670086451911022fba89241994a9a57808087308a3548014ae86be2a69a97908088388a34c80142e86d5ea15d8403aa682d3314c80352ee5a62c35c4024aaa8bda8b9ab2500447410d14cc025aac8a56e35c0244e0dabd4499af4500447410d14c06756cb4c58499a97688088388a14c0465e914adc6b9a55688088388a01a55688088388a35c402426a7d5a8a9a56808087308a98a91b180c7208a88277a184c5110e58ad3a980e8208c582f59984e61110b8a935980e8208ca0ad35980e8208c98ad55980e8208c00a935980e8208c982978984c5110e982b78984c5110e88a57a180c7208a50ad38900ca20ce012f59984e62910122f4600868494f012d38984ca290e012f58090662a4f012b7808c8531d3202f58090662a4f1218403ae682eb3b464fa100a61848ad9337008612991b012c2522a93ce3bc6a99900c508ce9812c25a2aa3ce30012c2522a93ce3bc64fa100a618489468fb100a618480464fa100a618487d6379100a408cc8daa99900c508ce7ca37a100a408cc0120614ae8a3dab05446836eb2be4814404656f34adc64c2b77008612993046a99900c508ce8ce8fb100a61848011c6142e8936abb41f59100a408cc]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79320 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79321 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79322 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79323 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79324 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79325 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79326 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79327 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79328 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79329 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79330 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79331 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79332 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79333 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 2, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79334 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 1, 2, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79335 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 2, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79336 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79337 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79338 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79339 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79340 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1dcb501dcb4f1c875a1c8759074b420ca468074b411b4b1f09498409498508313e1b28a71b28601b28f51b4bd41b2a2d1a092a1902480186fc1805be008aae074d31174f4e15246a074d30174f4d16a10906cb1f05cb41152468074d23074d2205cd2314b13214b13114b13e05ce8614aa5b05ce8713c58e074e4a074e90074cba074e8f074cb91287a306cbd406aa2d074e87082a5b074e8611019e1003c31003d30f8238008c18008c19008c17008c15008c160e866b008aad0d80590750b20ca46a0acf4e0b21090acf4d05cd3105cd30094fcc095059094fcd09505a08313208313107500705d00607500607508306a8a706a86005ce9005ce8f05ccba05ccb9040ee8042d170394870283ab0283aa008c4601873a018739008ac7008ac6),
      (13, 0x2307a322ad1d228ef303891721066d201e681a14951f458e1ece4a09512809512709517d09517c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79341 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x3f8ee83fad1737892a3d148739cfcd39cfcc39d05a39d05939c98539c9843e4b503e4b4f3d09173c02383b03ab3b03aa3a824839d17d39d12839d17c39d127380ef3382d1d3794953683d33683c335002e348737338d4c338d4e338d4d338d4b338d4a338d47338d49338d483207382f06fc31066b3087382f073a2f07392e85be2d0c462d0c172d0c192d0c162d0c182d0c152c0d4a2c0d4d2c0d482c0d4b2c0d4e2c0d492c0d4c2c0d472a075a2a07592a0ac72a0ac62b866d2a0aae2a0aad29005928073727859d268bc425866624059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79342 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79343 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x659ea55eca0a64c3965eca0b6211bd0747306198770946b963c590083148621e9b49272808372761a15f61a15c61a1e30ad03c0ad03d0ad0a70ad0a848a7e55a3d934f186c4f21ab0acf2d0acf7061987b61a1c260e37960e42860e37860e4275f87a75ecb8c4eaa2e5eca71502a9c5eca735d81a102839d02839e5c85ad008aca008ac8008ac9008acb008acc0837265b3eac5b3e9d5a3d0d594141583ce3570334440703440706440705410aaf410ab2410ab0410ab3410ab144070444073c44073b44070856866e558c0054005a40858d4c4b4353a46e524bb74c49f051d14451d1454d8c1f5032b04f21bc4b38694b38914ea8f64d8c1d4c50034b38c04a0baa49273e48a7dd47c17146375445030e4406ff4306fd42064f410c1a40859d),
      (30, 0x6b9e6d4a17a66a0c6e69b990699130688cfb6707094f18664c4bcf6591c54c4b0f4c4b104c4bf94c4bfa66a11266baba4ecb204c4b4466bab75eca124c49f24c49f300875c00875d00875e64c42964c41a64c41b64c41f00875b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79344 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 3 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x7f05ab7891af7e8d897d85bf7c058c7b0c1f7b0bd17a8c37798c387691e57891b27791b47791b37891b17891b07791b57691e47791bb7691e67398637398627398647591dd73986173986073985f74867173985e720c0e7180c501870b70858e008ab6008ab5008ab7008ab86f059c6e058b6d859e6c059d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79345 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4f214991c74e8fc81a4ea86100875f5eca0d5eca0c0945f7621e7986bd000ad03e0ad0a985b79a4f214b60e40060e4a460e4a34eaa5a5eca72502a9b5eca7402839f008acd86bd01904e258fc78e85b7908fc7db8fc7dc8e8372410ab4440707410c1c7392c77392c57392c6829a93829a94829a958299507891f17891f28d98b48c98d08d98b78c98d17398b37398b27398b17398b07398ab7398ad7398ac7398af8b812e008ab98a062d4c46e651d14851d149894b4588070a51d14a53a47a524bb84c49f151d14651d1475032af4f21524c4cb24c4e884ea8a84d8c1e4c50044c508187107786bd8d85b79184d1e684d1cc8303c84407004306fe410c1b7392d97392da7392db829aa0829aa1829aa2829aa3829aa4829953810abd80059e),
      (24, 0x6b9e7b53a14e873d0453a14d5ec98a5ec98b8730d24307017891f07398ae81167f94376c689c9c9398cc4c46e792c98692c98792c9578a070292c9884c4b115eca134c49f45032ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79346 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79347 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79348 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79349 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79350 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 3, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79351 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 3, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x968b25971afb969711950c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79352 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79353 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x968e299a20eb9a1711bc864ebb9afbbad0b1b975d2b63bbbb63bb9b811f4b63badb7a11bb63bb3b63bb7b63bb5b59e69b437a0b32715b22107b1bba2b1bba3b0a7ceaf9e66aebbe4aebbe2ad27ceac3be4ac3be2aba715aa3ba3aa3ba2a9032aa81e66a711ef998c09a48e24a48df2a68640a48df0a48da1a48e20a48e19a48de1a505cba48defa30de3a08deea08deda08deca08deba30e29a30e1ba30e22a28db7a18dc1a28dbba18dc2a08e2ba08e2a9f809e9e05ca9d064e9c85a99b50b29b50b19a0e299a0b25998c46980636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79354 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 4, 1] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0xc88636c70c46c70c09bb8c47bf0ddabf0ddbbf0ddcc68e2dbf0dc8bf0dc9bf0dcabf0dcbc68e2cbf0dc2c20deec20e2ac20e2bc40db7c585cabf0dc1c40dbbc20debc38e1bc38e22c38de3c38e29c20decc20dedc1009ec0864ebf0dccbe064ebd0bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79355 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79356 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79357 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79358 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79359 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0xe51270e46ec9e46f57e39acfe39ad9e2cde3e1cae1e016dbe01980df660dde6417dde8c7dde3afdc1b32db970fda64e0d9d3cdd85d54d74d8dd74dbed69aeed69965d5e520d4e4edd34a01d29273d13bf5d08384cf855fce76d7cd83ffccc989cb04c7cb04c5ca8456c90038)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1983
