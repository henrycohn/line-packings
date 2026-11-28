module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0154

private def images : List Nat := [
  0x8090e9900b3328e94523650ea201f251011a198918910abc043aa4cac14403e466247193d23650ea20004542661350ea2e9148dd33b0808008a9204c33aab94523750ec202125100fa19891d60f48d923a880a41e91b2475100083d23648ea2000243a2402ccc924748be6c5100679e558b549200549998f1012454004408d07329359015829f3434e32024c546a879c640398a9d11138db5122060288e9ba82440c05119340a06036a474d73a198f1012454275331e20248a830c400a2a44aaf71880131489562ea1991101245498071853a220b2bcf2ab5502a04078e914b265598113d1ed548a8100520198823d50a0010511f3434e381e8d7c94920051049447d50d38c55449e021d51634f2abe0a4900269e8f8c949200427100642990ace408288faa1a718a0033944ab13349e717b2855080c310029a9147c5238cd6ea95a6044734add52b4c0440ce9880b23292320406d08a8bd8092891aa1e71d66663c40491508818614e8872cb2030c28d10e5940061851921cb2b6667444049154648045184f442834d1f193166011b2122060288ea9a0012184929f5748488180a232ab1ce29750ec202b1331e20248a93a6664440491540120614ea87b560238c29d1106ac483008e62a919808c30a3443a6b138c024d8aa452281804731549a4543009162a4f489040194c75671120803494ca45e241006531d49c404408d283aab69a00121847aa931200672893646b35c523750ec20123a4d71734c022473aae2e69804ab4ce8880922a491c66ba39a601123a4572734c0210125428f69c692024c5522f38d2251006931d48a4ce1009042a556c1c2448c05119512880331d0a4d2a930808d0ce48e8e332220248a93a0664c404915492804608c975611a99cd008a892a80408d2839656b6a6744404915289e8f6cd4810090699d31012455203a3d3262cc020a6883c043aa8c64c045184f442b06891230144755e7955b152040254727a60c59804120c0241cc9d56f1d22993166011d3341a01151452a40230464ba90030045184f4426242a91010ec9ba0b9a46ea1d8400aa883c043aa4c936af3aa234900ea89103014464e4da3cea88d2400182338885c2b26beb13aa634900a11006a31d34c5d0122460288cab5f489d531a4805010235250695e241804839949acce0090c24954889c0331048aa55038488180a232602184863a155cdd5332220248a9026663c4049150,
  0x8e11a746452b01246146887356022a511192ca3a8e8a46c91d440522f48d923a880abd44046466246022a911192c9b80454248130ceac28f48d923a8809414403e866246243ab120166648158288f9a1a71d448740c051193049861468872cb101152309a8751a2442460288ea810233a50aacad6008e988c95d614011911192b9ba4022a061350ea280464c464bab09008a888c9651ce122123014465666651e20248a8098601234549e912213780875518201992411ea850127a46c81d4400806649048a9f5752291b24751011a3d23648ea202557a46c81d4402e9148dd23b0800414403e4662475011504098674c138288faa1a71d04874480599921ba914c98b3008f0115240986854c40090e651519a84884c80699d4320402424aa3daa12215201a674ea243a2402ccc93c4884c8059994]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6160 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (82, 0x8090744739a4202412101209c80904429399f22a41e10120dc80908840481f2196ad90120c08090563e54ea1aa45d8f953ac7891003b08eb1d84748ec23b07611d4390c161684d28ad222c5691142d09a615a45787d526c1651281f54990faa4d0d8b1c06c58de3548ba192a4e86d528436a9442d093204077f0c423985e3c6a2b48621684d50ad21905690c62b4861149ccf0980ee84ab6ce13263a112db480880ec44b6ca1325a9112db200881004218201f549005945907d52383ea91e1d255d0e92ad04c969836a92a1b54970daa4c0643c102eadd414403a0bab78851004c264c5a11570407a6b48346c1c165168080b2803811b0104400043fe200018a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6161 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 3, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6162 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 3, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x1b16389c07728b66fae35250137091e1b8445ca24d6a512631360e7e1ac4738d624d66931121b1636930d7ac986bd859276a0595980d8b1b0c87032643818330d44190e0281656dc5126b40215b4990e02cc233f86319cd308cfe979206cbc90323c485e2e8ce916c662cb2191e5712e12a2c7e93173d01ab2ac5228a12a2c7893173cc1ab4f2522b4729179b9449ad8a24c685126322738a913173c898b9f24c5cf8262e779287fa8943fd64820e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6163 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 8 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x75157b3b87e21dc3f08ea2af8730a7e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6164 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6165 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6166 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x12090688e399e4684dc22c93fd0e4268892f1a4392b32115fad003fee821f4c410f98a007ebcfc26587c12023e09019ec56a0f01712780b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6167 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4a055d3086b3d925132c21aca09931bb1d2cf184358ec21ac9620ff63086b4162437caf228f5791473008719804386bc22925f8b532bc923d5e492abc22115a854bad42a5956144aaf248e20241926c38dc80905a40483320241790120a91c73409b0e3222a41e91520f842181a080c210380e0ad42a657411bab9002d5b90202dc80f96e4082b7203f5a854aad42a4d6a1528b50a92108608acc31055e41eab1201757907cabc83dd62403ab1201c57907eac480615e41f4af20f856063b8643c05561448a5306052a066224bc6d361c6aa85f5b53410a294c1694a818e9c4bd30e92aca6c38c4264b441325a351b45ba6c38d942d2609e8149099317a713b653898e27b10e4010ffaa6c38cc043fe6021ff4010ff82607d200003120001873d8aa7a582ea528158c920039),
      (35, 0x101207080903a40481a471ccf90120f11a123c8d099469927f34484c1925140892f1967b87ab24a261a24aac1325a44f40a433dc3e0264c66c74b3b620ff43107fb5883fd2ca1f40660fa1b287c91883f54c2108f610847308424d842120c2109261084c2502aed28157a940abc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6168 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6169 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x700b5307484c83a425e6e0bbe6f9032b7c818cd8367cb11f66360d613707d05b83e8cdc1f286e0f929ac6de9b61768d90a2f6b8733b5c3999aa2a12ac0a2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6170 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 2, 1, 0, 2, 1, 1, 0] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6171 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 5, 2, 1, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6172 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6173 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 1, 0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6174 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 5, 5, 2, 1, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (54, 0x1f81812fc0c087a04914003022001803000c007e0615bf030a9e81272f4093873047539823a5cc11d8e608eb7200043f03009f81800fc0c017f04913f03059f8182afa12af7d09583e43091d412a0f6094f7100043d02429e81212e608cc730465b982339cc119aea0c7d75063e3a831f9d418f6f20a1b780cca3a83229d4198cea0cd1750644bb06619d41910ea0cc57786413b0661dd41904e808be73045fb900005c80008e20001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6175 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 5, 2, 1, 0, 2, 1, 1, 0] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x800615c344abe1e1849000c16810475bbc3225de18f70208cd8006154344ac2001805000c157f049c42cceddd86facef0cc57786444206619fc1212fe093981047640823a60c676eef0cd17786633bc322a083328ef0c7e77863e3f8242a04119d0208cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6176 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6177 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 2, 1, 0, 2, 1, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x7784a8454253e0411d4ef0c7d89850dc08233204117f1008be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6178 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 4, 5, 5, 2, 1, 0, 2, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x478300e38123d1e0c1d8f060d4702381f4256cfa12b57506403e84ae1d41920ea0cca75066ac60662dd4191f1e0c258f0613c7830a23c184d1e0c3193860747830c23c185b1c09338d047349023923811e322000a8f060fbe430322c00311a08d79100033e84ab5f21817200c178b002bc782ff63c17f51e0c108f0609478304e3c1822fa12b37d095a3e84ac9f42562f90c0f8b000bc702412341190ea0c7f75066a3a83235d41992ea0cd38c0cc23a8322dd4198eea0c8c7506643a83349d4191d160058)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6179 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 5, 2, 1, 0, 2, 1, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x978548cd45ad2783f1f3516b2990fad4bc2a566235472f0a909a8b59cdc7bea306faf3c1f8e9d92804dc7be65a426b311aa79692c04a87d1272365f371ef896909b4d45ac66a2d61321f5b990faccc46a965e15292f0a939692c0ca87d16543e4f290a86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6180 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6181 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 2, 1, 0, 2, 1, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x4c87e0a86143d3516af990fae50484b65e15252a1f47950f94cf82ade7c15713e0ac5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6182 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 2, 1, 0, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6183 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 2, 1, 0, 2, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xaa85445542a26a418415008dca685465384ab1ec18e54e12ae7b063c5342a6a9011db460952a4046cd2c253a8c129d4408d9a20476d20233e8c18eb4408cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6184 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 2, 1, 0, 2, 1, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6185 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 1, 0, 2, 1, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6186 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 2, 1, 1, 0] 6 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2b216e9560b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6187 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6188 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6189 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6190 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6191 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6192 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6193 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6194 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6195 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6196 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6197 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6198 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g6199 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0154
