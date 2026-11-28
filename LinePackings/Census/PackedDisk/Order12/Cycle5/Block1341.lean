module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1341

private def images : List Nat := [
  0x610147592a944e3b32342280f92046b556e940c96100211812b51f04ada503091acd3679c6b02051a59b33bcab6de505d460239270185274174bb4a90185075572bb4a901850ab972bb4a91180e9416cb55251180e8596ca4d258aa827a2e401a4d9aac28a1e401a8d891409b2c8119d54da342300f9284695e0e5d460231277a2826cae401a0b9b2362280fa20469914063aa811a178d9f42280d92046891409b2a8119d71100cb2a2eaa6671100e53270ba6a71100c5562eba667a5a2c4285371006800c440a9362acf6008650a978224f800c440a5662a8f6008650a968224fbd56e940c961002b804471a74532291425601889ab98a65a342280f920467008281af45224da5a6e53049810063004483ab653269018502398bada691100a921ecb522703089b4e8b19e2f7890a30255612178bcf7550456c900491809baaa11a17b9a120088fa214c639362400bac8c2048cb241cd1a6f562a822020f41a561d5d04dd60349a503ab3231433c6c8a900c8392ab4ce39090a30216611d58d14c9d8e0239231d9d04d560349a505a71231433be889808281af4521ed12ad5010d34b1d0052ed120cf2ae501d18e9d920341659b1362380bac0c2991c062ad0309149aa82201cd41a168cd362300bab8c289180b2a8e30912b9a0e10113611540284fb526d2c4e98aa8220192419d66a242bc2a4019cb7aa82922e401a0da45362300b9b8c2611409bac811a1561010ab932bac67011cc129078da92122920188bbc1cc01a12121457d2cc61140b3a6811a1512acc010c9aba127a2c2a49a401a0b91a0e10115611566cae6a21e400951a2a4220190419d614af001889ab98a89140a32c8119d303ab7119056c24a03af0119056ca8a6c2e6922840094f62a82201d241a161ddcc4d66022a276a282942e4019cb03ab7340456c90aa11408b2c8119d3b11408b268119d58008291af4521eda2ac28a1e401a4d611409baa811a17008c82298fa5a33100c442ad573271922826c2e4019cb64d362380bac0c21228a30213611d60118a30a0fa22576100e9d530bac671008644a977416d022426c2a4019cb031342380b9c0c20114063a6811a1502a828a1e401a4d02a42201cd41a14100c4922f462a2f011408b288119d3045342300b9b8c2011408b268119d50008281ab2521ed12254010d1b298e1228a010d3b31d00118a120cfb5250a1140b3228119d30389011915b496d9514c8d8e023923100c442a967327192282bc1a4019cb008c822997951f102282941a4019cb0494c8d0e02392302a4220190419d40328430a0f5225603284309d252216032a430a0f5225603264309d452216,
  0x30094129178bdb210097342555b5e810097341155b5f21009533a134adb7042ed348457d10a710136553689c6b01a541214f8d9848cea2b29e0321a5a901164d3679c6b042ad95ccb2bd028393623013a284685d6d950c57a04002acf120d12b69200913558913d58e300562298f8cd3530054229977c5331101565a2b4ccef100d3231498d9f430096129117d1b21009533a095ddb2b3a66201904095401189756035de46a0811459b33bcab55a2f450456c8c0b2a3323009ab8c202a3323009ab8c210095341136ddea011975484fac10640813559f53c4ad01197550517c9065327523809bc0c230094129177c9b01009533a135dda810095339135ddb09baa6201904095610093331d14d577051ed448455c0c0bca8d440455b8c071a1601053a31480120650992a22ce121ea302566121493566bd1e01222501a4412910732d412ac801894941cc81009b55cb19e6c1224a010d4b31d033ab0008979214cbbaab848c56a04083aeb950c56a040ada6b740c56a0408aad323009ab8c262ad323809ac0c210092341c86aef5032a6241c244aeb63a7622811a20465c2ed950c57a040732a22020a41a57ab262201ca41a177327622811a204682eed950c57a040532d323809ac0c28d95323009ab8c2b38d4010538b14801186b3a62442ab9191010156711944095201894bc1cc01186742a244aeb30092121507d2cc20053758cc5d6085090c010d6aba1283aa6201924095601a4c1290475a9175a66201904095410092341c85d6cc819d200897a214cada4c838c95100210090339885d6d3bca8c838c9510022004c758ca4d61220053658ca4d5d0bd1922280f820469daac838c9510022004c33a0a4ced5b41c62019240954ac1c6201924095695a8c4285171006956ec838c95100245e8e940cb61002050975484f6c10604857341cb4d58413813231553c6c8050514594f3cd84b510e53053810061020a32244652ef00186241c244aabb31d42281192046b524c4285171006031d4228119204613011229133bed4b564c838c9510020564c838c95100255a628a1e401a8d0090433a13532b70090433a165327544a826c2e4019cb731362400bac8c222ac08b268119d522ac063a6811a151008834a0fb51ab22a808b2c8119d30090471ad45323322a80b3228119d3452c2941a4019cba494c8d8e02392310088341d6a49ab22a209b2c8119d5451e26cae401a0bb522c428537100622a209b2a8119d70118650a557221722a6063aa811a171008834a0fa36eb22a20b3268119d50118650a5672215459e2a49a401a0b10088341d4936eb011c262a9032257a31362380b9c0c2,
  0xbaa3323009ab8c28aa7523009bb8c2100d3231554c5f65d666bc1a0121e530096129138bdb4011d3659478d10210097349156be2a00917341cbacd84]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 5 29 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x10d490086a70002acc06182c030c190103830043520021a9a000ab2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0xdb45c088ee6470beee1b68b71a91a60d4ec606ebee4375a571a9d898c5cedc67871236df770db45b0a950606a760234df7219e1c50c5cee036d0442a541c19204a8c5cee4608c722e13d517a8e68b84f505973522d8f4a1648a90a2a3c856d1742a54031454758a6e0bc53705c28a8e713e73c09f39d83f5e082613e90fd46987b496c3da49a1ed2500fd46907b491c4088d22233e8128bb3088f9dc48e18423f38f102edb888f99c43bbd220446a0f6a0087ebc0c389cec1ed4030d5c1707771f83862441c4e780db45d06ae0bc3304161883e40c41f185c0c902d0a9e1503e40a16708503a642859c4140e9a09807704a0d942202481004b907c67f03445481da39a0d39a90457768304fdc1151560bbebb0533aa825720811515407ce5203d87781a09680a0972040365),
      (93, 0x41c84c0f69369135d8ca7c16253e0af20e425891ccd489aeca52786f28b058907212498e66c44d76926399a8a949b49bac6c505db715292814111aca088d450446926eb1993d77a454a48e4dd6352779c78a949349bac684c70c215292d907210096b9044a30f025187790720fc949ca441c83e24b3aa922da008e7d76460e9623074d1183a6489b2ce45dea921aa2511365a47fe24e43545020e49f10b3fc883927a3ff11a201ec90ffc46c7c8dba3da4c71a6d2b8a29a7056d1701b6714152a0f8a29a6856d1723046411ed1048f6932856d0442b67141ed2648ada2d8514d322b68b71e74c38a950687446703a3b0a1de31c8ef19047446443a3af60f6a0e07b507c7475c41ed4180f6a0d088912c44773e3973b90db45c88891244477383973b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x8ba89a45d45022ea2515f85b0b0e24e435ea921636b90b1b74aac57458711b2a61ce961c4687c9fe445dea622ef551177a94afc2dc56787521af5510b3fa0859fe65563221239879530f6098e61e3e4ff3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3a47459d83d9cec1ed0760f243b07929d644d4eb226c748e95375ac59cfb67886bcc86c3f27397a4e90d7998e23834706372350f1b193a0906770c46fee091f283c1b4fa78da7d5a6d3ea72bf0c8161b7cc86bd506b1832358c169558ae0c9d04a54c39f2c36f40f93fc0dd6b146d4096339b411b0fc8cd08a20673683358d3e1ac69e8d43c6469351e19dc301a11444ce6d185e3e212f1eef178f6fccd879a66c3ea3361d39952ee4839b9664e8f9226e7f973cde0a2c1606349f920e6e518ba2f09bb36a6172d71529361825e74c12f3660979c304bcf9825e785c28165f11340fd77e89850a43f51945e3dd72f1eec178f6e03f51925a3ac32f1eb2088cfe84a2f16223e8c2eb26a973cdbcb77d265a3ac62d1d641690694b219e8590d552c867b16435582601f0110126),
      (46, 0x8baf9245d7cd22ebe315f864cf9f0a2435eab2164d990b26f4aac63e64e8262a61ee9e7cbbc7c9fe86eb5bd3de8df9ef4700d87e4a7bd1dc3de8ee9c4706485937c6a1e343de8ed0cee258f7a3b63e507722ebe41175f3086a89644db5e3d3bb510d51448591bc41cbb92164d910b26f083972e64e8db201ee99e7cbb47c8dbc7810ec3c08769dc3904eb2262759132)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x2306de9118b448bb5444b7083266fb91123bc888c5a3439f7326bd271337dcc851bec4262cfa0edf091cce7898bb90490acd2485489118b8697a5664b705624cdf012a30169517c64462e2250ee40ffce789337c2490aeb2465765202cd490162f4262dd23ea6791cce888d299e460dbc9f8f071176a868ac525431aa1a247789118b4e873ee43eb083218d5110a37d484c5a041dbe01f582b1044acc80d34540f3dba079ed501a3d47fe7373ff3a09f8f06cfac20e7d60ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 5, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0xacf1865562402a50cf557e40aaac47f54a19faa1ced94e8c60a6418452b045293052947e6e8a25f9d50829e280f7a53f87949e03394e88ad27108693884369b034c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (51, 0x30a38b582c952c062fa5fb9afaf5c3f97adbbab5bd3c5f2d2d2f5b76d79b4bcb63c4a5cf7a12e7c7e970e760b7e3b25df17b2ebb34173e3f6b873855bf1d9adfa3355e2dccaf16af501e9ba80f6e9407ad4a030e85018f8a80c4a13f88fcb62ae85a2108ad1085d688424b442195a210aad6f4cd688430b442145a2109acc4b3d6489c4b244e1592271ac6fb01613122af20e1579064ab906955c834cada13d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (51, 0x36837c1b2c954d8e2896bf091359d3cdaac51ed1bc176a29f4b4dd3c5a5a07ed2ca7b3f0c1a1f860bd927d3ec93eae649f54346a8ad92686cc9342668557bb42abf1a155ecd0aafb68557d342abd5a155f2d0aaf867dc75b3a7e7d9d3f44ce9f9e674fd0b3a7e819187dec8c3ee6461f63230fb59187d6cda0fd6660f8b2cafb594e38ac93ea66461f831dd2698cdfbec53ea1629a06b130fc98987e2c3c1ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x801da53e3d315c4a498e1dd057fb882319bd99fdb210f56b017ee9933d3b3f9f9213cdb02b87d792fb19b5b1c3bb9eeade15742f0bba174e1c38912f7e54d70eecfbef7651efca8ec66d827bf29f3877951c3bc18f56ab8742f2d3a17765d0baf4e85d0d70e26dba11251f5e4bce252467cee823e3c879efca8cc66d8c7b7071b8775c1c3ba5af56ab77a767fbcd852de5c010e682bf78d60039ed01dcf6866e7b2bd784ffdbbcdcaddc5146ed6e0475f45338776cdd7d140e85de7742e8a3b2c845c6e50aebe83770eee73ab78ddd0bc04e85d2570e2443a503d5d281d4e940fc6ef4b938778bdbbd2dee85e23742ea0ba112d9cf676ee7b3b6734164b9a0b69cbce72e4455e6fd298b8dc979c4a4b4e1dd04703181b77a5c5bf91a2dde96e6f62c2377a5c1b916b8db02b7),
      (44, 0x83d855bc295ae0d74e705298c6337d9b8778c1ead572e85e3a742eabb871315cf677104538a8229c2c114e2208a700fde7ac82341ebf2c59e06e956c66ed570eeda409abb9d0bbd4e85d1570e231b1dd3118cdc4ee1ddd0756f2c3a1780dd0ba4ce1c48a63ba61b877681f7bb24c66f5d70ef18bd5ac09d0bc4ce85d4274225cb9eceea03e6d4e4455b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1341
