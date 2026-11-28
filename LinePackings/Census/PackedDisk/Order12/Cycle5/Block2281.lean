module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2281

private def images : List Nat := [
  0x7188065a6aa4523128c0442aeb4da5018807326aa4523201541221279db72028a1221279db7201cc342b348d77008c8232ceaae710288c11a0e9a6b7800c275ab269569801c434af548d6d02563ab6057c8c00180283aa464d2ba2880b49e8834e3008ce22a8c9a63703080a2a2893ce3011cc11a50aa577b3080a2a2893ce3aa563bb6057c8c0acd23badc56c0c00284823ac6836b3010c2742b2bb569010c275a70ab569bb563abe458a0c0bce27abd456a04003563abe458a0c0000482328672e710104863ac682eb301046552e8935f100948011cc89e75001639b6057a0c055080b49e8834e3201cc11a50aa5770114273274bc4e90114265232bbce92004a342e893db51014432254bc5ed00888332caa3e330004622a88935f102880a49e8834e36a563bbe458d0c0ba563ab6057c8c0010c263a70b556963880b2a68a44e30380481a42451ab1280444ae6855af0104654ae8855af0088a33a6cb453553080b522893ce301048532c6756710104662a8895df10008062a2893ce300080549e8834e3120c083aacb4d65120c075a6ca45651208092a8cb45e70110254af0ab5e71208054aeca45e771840b42a8935650118a11a0e9a6b71291401a12795b710106552f2695f1010cc1220e9aeb70098622a969a62f1014444af489ded708c085aac9a5654184084aeaa3da51300452246856ef756d38180c228480388c3090aa4657018408224aa3da5008c0442ae9ada53200283ac464eab0088a33acc8a67501840742a893565001441225489ded01840442aa93da5008c083aac9a565008c07526c8a56512254019d0695776580471a0244aab009c6232d0aae690110233ad0ab66bb4e917180c228480388c1228a99e3750880952ec8a5e76188075a6aa4523028c223ad0ab6690098433ad48a66b0300471a0244aab12804442c674ead34002732c455269008805328e9a6270088054aac8a5e750acc01a48895f520154119cc8a6772018a11a0e9a6b79da917180c228480088a419cca46d30004622a48836af0080452246836af0008a119cc8a675008044428672e6d2018e1228a99e3750ac8011cc89e752014c1225489df712004942c672ead0104654ac8836af0180283a846266b0008c1224a89df5010485328674ef10104662a8893ef10004a01a08795b3002517180c2284833040b3a68855651014432212bbead008c043a6ca45651010433ad0ab66b0184063a68855650094433292bbe290088042a4ca45e75088044aeca45e70384622a88936f12284064ae8855e712004542c674ead33840642a895d650104662a48856ef1208082a4ca5de7010c25328eb4e29,
  0x284044aac89de5000d012a846266f0204084aaa79da50100264aaa79e2932040742aa95da50204622a50ab6ef11006442ca93ead1288044aeca45e7010023328a93e29110067220a95ead100ce82244552ed3080463ac88566b310027328a95e29138c0442acb4d651180443acca466b7de928a882019895584801a12795b5708c0b326aa45250188c12a548a5f70184042a4ca45e58ce964b0860094f0104a32212bbdb5718408224aa5da5018407220a955a5008c07326aa45250120e34af548d6d12156011cc89e75120065118eb567150880a322eb4d279d6364b0860094f5088063a70b5527008805322ea4d27008065118eaa6710008a1221279db51280441a50b55af1200491a0eb556d0104652292bb5f10000411a0e9a56d5080441a50b55af4d563bb6057c8c09d523badc56c0c040a54019d06957765880a2a2893ce33004822a92bb5f1100ce23276aad312004a32212bbdb50004622250aadaf01048619d0b55730104652250b55af0088a33234bbd33008065118ea4d311280441a0eb4ead0184822a50ab6ef0280411a0e9a6ad120065118eb4e915580411a0e9a6ad0304622250aaeef50880a32ce9a6270308a1225489df7140064114cb4e8f010c263ad0aae690104652250ab6ef00004119cc8a66b000462220e9aead010465220eb4ead200c25328eb4e290104833a76ab57101046442b69adaf2004833a76ab5710104643ad48ae6d0080622a548a5ed010c2652ee9ae2912006232969ae2f0104643a74bc56d0110285aae9ada71280433ad48a66d51040442aeb4da7008c06522a93d25508806522eb4d271200433292bbe2b009c4342b69a56d2018e55a7548cf1202cc5523348cef338408224aa5da533040742a895d650098433a74bc52b010c26522eb4d693384044aeaa45a5120805328eb4e2701102942eeaada701102542aeb4da70128a1221279db7408c083aacb4d65011cc342b348d77858d200948695f52014295df0ab4e9b300471a0244aab10184552369a4efbb6557a04601151710c0b42a893563b018474d3489c6b12154011cc89e7781ad20118e58d35010c0742a8935630188e12a8c9a6370018474d3489c6b610c0b3a688556330102849b4bbcab010ce12250aadb7408c075a6ca4565009c623276aad3130102855b2bbcab0104a342e893db510144449f4bc4ed228029328675a2941840742aa95da53200283ac46526b00880549eca4527012ca1225489ded61880b522a93d230508a119cc8a67704848232c672eb1018806522a93d237300481a42452eb202ca6522893ce30194223292bbe2971880b326aa452381880732aab4d23,
  0x6008e5090695e91708043224aa46ed3284044aeca45e5138c085aac9a5653204084aeaa3da531002652ea93e29b008c509068564f60804342c893eab13080552ee9a6271100642a4ca46ef0308a11a0e9a6b71180452250ab6ef01848232ceaae71100d042a8464eef008ce22a88936f101154119cc8a67792040852ea79da53100283acc9a6ab0288c1225489df730804742c8936ab3004883ac464eab0100612a8c9a62f11804442ce9aead0008c509068564f018041220e9aead0080433a888366b0008e5090693691]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xbeba20498df0186fd00a49400231be001250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x1c0c3200122700898601dd6a41a8cf60c80cb058363828012c0e2d4e07168904c45702003640e2d0a06bc00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x931bc02924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x234fd8209dbb10cbb908984104121c6218b771046ae07dd6283deb8c1d80cf0e424d06e04703502621911470c6ff285c33b42e1aa6171d990b4d780564954290800130142090cb684666582000600f003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x6222bc304a6117a35c0b9d6ec5aeb1e06cae70353ce8ac49d45624ca2b12561608a20ac4ab45594fe2aca70149df38a31ab84e075226996c12c6fb81af01448065a2300d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x9728b04b99120702fa92a482492293848a744238983911673c7c8d684609bd22c69e1117c8087a99842f5c120854b8e34ff85aeb183e46481fcb718fe5b847f2dc440505720283e0fe4ac47c8bc418dd3f1ef2708f1d750769b243a03b41a81678d40f4873091a2699631c69ce01af0106f8dc236008d1a81e38d00d8467027a3280cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x4ea7f4104e509862c48bfbf3860b9a22fefcf97b415cbda0b85ed0502ea5a715f74fcb8a9a25a83b42dc49316a0910b3011e59807a2cc048142354cafbfca508ced2ac8a39638a4ca11ab057dfe61da6bc1423420ab229456494c2ac8a21501148a11aa053c0282846ae94a49a0a397ce508d3e278cce93a66789b00044c8001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x20b24c104ed18865dccd3c20a2090d610c5bc082355cd3c2086872142d409e99e11b837023666013b0c88a40637e4c2e19dc170d540b8ecd194dd4cc9340063852d0980a193c69e4c50062628030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x5cc7d82e9d3864a9063265a61862bacc311ba7c0aeb30c5889ec5e90f59b7e7acdb7376ce69bb6bc8622088458d01376cf29bb67a4ddb39e7946b43bacc81e2f4a8eeb31e57db843b6eb095f6e14769b0c75845c1a819d9b100946f8d5674845928486b1ce2de0db20887389d42848719ce2ddce4137a7180ae2cc047142355c88b3ca508d013848a49bb7c9cdf188a559149376f94156450cdb22fa508d5c376f9014234f0db22bc508d542befc994233b8ab229058e2902846ac95f7e50769afc508d0b2ac8a59ad6654ab228c5404512846a91b100b8a11abc64bc112befc81423518d6a2526a4949)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x627508304a60422d4320f3d1905a71e83cf454169c6a07180101a7d47fc6051563958ab1c9cfd77ce304a6d3ec1b809a66604b1bf206bc03)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x6222fa304a62422d411fbdbb88eeb7606caeb0353d0a23178d0f2f128619151608a30b0e68455a0803b4d943f5df60c129b84e075826997512c6fc01af01cfb0808858363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1127d3080d5413fe394207180501a7d67fc606)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x135b3d2a417885166c7a8fd8ed35d982a2cd87497adea87c85141eb8c9f49c94f327327993b888b3d2709143222f94275de7138ede6914ae81c6a66223d7040d95d006a79e4de4e4a1e5e204d321c9adf281608a1a6bbbe45873409972141ef2730f9d8ec769b1e2703a64c02b809a65bc71a7ba06bc064bb1d88d015652d074c9683a72236609c2e68088ddf29454cc4abae0a449e7922780c9453dd49f1d8a2f4fdd25eb0a913c014829c723d2cc11c321c8e196f470cc6235d7187bc9dc8c75bd1da6c389c0e9c190ab226998c45e9c701af004a396608a0552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x12e5b115895d63049ee57f27892e65c4fdc80a0e061a5585562bf93bc952472a845f65625740c127995a94c4ae5a8255854bab52985508d704b9af725498592e4d615895ceaaa7ab554cc79586384fdc8040e061b558547aaa66355223fea845f524893ba9cefc48e2470a6927723890129648094b2470471200)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x5b86ca12a81b0d4267cb685bd5ac9862d319ed67eb523400cb584363aca012d628d02b1467b2546ca1a81db9610e82a905a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x5e43b72f44c3179267c4c800b5d83a32ea16808e0e824706c75ac3a32e4012d700b7a470667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x25d048b0c521892124ca72d4253878fa9a249999a0a0c953f765fac29014140740488ca83ce1cc26a0ce09118c969cac3c0164a9c73192cc1919e8a7ed38d63c547b192f9d8a1a7c4b8de5561e01b1037e448075ac3091212011ab0a2b142e1aa0c2968760c000afe18cc020e8ca586c752c3a0b02012c000b9eac3c0004002f0042f157f0c6abe0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x6dd87636f393cf81622173d3f3e0b791eb3705bbbf386eecc16f822cb780239bbbf3e55b9a237777c956e680db7508dcb7532adcd236ef4f8ab734275852d38c0a19ad3319b71aa2170d526dceb536a00099f161ed9df986c77d7b5eddadac6ed6d59aec2f683e3531789a62562d246fa68c046b406bc0ab7346cf96f1674956b341000e302844d802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x38d1aadcdbacee154e970aa68a03a60599a0b8ac3c067229eea078ec5919e8c7ed38f63c5563977e418a1a8c4b8e1c561e03b1037e19507a84b8f57654170b8d1be9587808e4539c71a370b23385105a7167ed38b717ac8b8552f101d300560da2561e02b1037ddc006d6560782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x25d06c2b09e855fc9d84ba76c3f748dab09e795a94c0ae5a8625d6b595881f9584f3aaa99892b09a59fba4554e4e88a6949c52c983a6b673d478d68e916e15166c93c1d751deba7eee89bd748b71a79938599a0aee454cc76bae0b1e2a5d35be40c50d3c1d009eb2a0f49d8091a3383b4654167b3341f1478bc4e912b17229ff3afd631478c90913c044a29ce3a91b85d22dc48e1963740067b2a0f1c1906c2e7808d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (17, 0xf3933e7d90363ea3651f20b7af808ae7c056b3e02b0dea1bccf4124d7bc06cbc6173dec0c68f50de97a0928bce4945e51bd2f18634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (48, 0x8b16b5c53298235b50d1964ec8c348dc589db22633131869158ac9a5c5e9e7a2f4f4317a79d8b106c45681fa2994db124b13898ccbc489eae244fdf1227ed88a4a4bea4c2e0e4f53109dad87f48bc384d620940fd0d598f864b714286bea1730570a1af98264a6427a552103ad90716f17a86f241af00a0a06e1048da281c1d3c0a0d8e0201a10084527f824e3f81019fa0276fc8131)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2281
