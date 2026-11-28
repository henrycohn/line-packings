module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0309

private def images : List Nat := [
  0x90a010cc9ba067520011112530ce950022222a619d0900444514c011941190e5c2425224031215730489400623aac50952400c4855cc50804a310e3ce220224aa1227638023388c54d31a1a507080822a8d0288e119106ca80a3086139109add58188060953489145008664dd014248010caa31c202a88919e56c05242804332ae8328a1100e3426971804856491adaa14a8021989740480128a930f17a8546008672612128069228d2be2280092455477b40e30984aaa3348242328946262f3380284aa82b562921460408eab448928c0811d56a80ca0906895f264c80a2a2243ce290088551878be487c554130803090034a14595af1280644a8d2be20508c473209acde88cd5413080301c24114c89e750088c339155c24043e2a90984018005484833cad8018a1100e34269049422018674524049461310ea4480550464326e856087aa426100601a0e10104549a254904030cea45028480432a8c72848a008664dd02018a120d2ac1c002844030ce8a4805304643ab0909002425551ded0104854a8d3be34835e8909440180233104829f59ca0d7a282510060008c1190e5c240008c4629c99c44894080519947d593891407a0460398430a0895560711461410dacc4801a50aacad7c052a80c47258aa32712280f408c0208ca651c99c64d7c51412880300445198e8a675032712280f408c40314613910a4c04121cca28f19ce91791406a0460104862a8f3c675945e4501a811ab26bd10128803368f8a24251006851af4484a200c814a04030cbabdb57c5121288030251791406a046041af4484a200cd93e28a0944018801194ca39338800d7a2025100698184309c88556e0308614112aae80610c2722135800c2184e4426b955cd4404a200c0309882414facead83d1212880349b07a28251006008c47326aa4533880861390daadd3010c2821b55d64e6a202510062014c40a46855e0208c854991abc00010c2721b15cead7a20251006855af4484a200d59b5e88094401880628c2821f59d60d7a24251006008c4a322a93d34910107a9233b4045484643a906c9440562f48ceda2880945e919db48a4736388032e8c20251524677ca291d18e200cb20048331d48cd681008683aad5cc12512af89c6964804508c87520d3100262a6f8a6b212200311d46280e30a938aca9601c61526c59531030c2a4e2b2a5e62004c5468f4cc4e302145cd25688803215093db5,
  0x54530043266e802b2699e22c50a0515164c871a5cc201f48cce34ac0c990c2722155b1541100e3426902894120d26c1c0a2a42419e56c1117cd54130803010292a8489d8e3520e10104549a29290031215730524400623aac500c27118aaa67154a8220186745327a22aa09840180ca10c27221358a885008664dd014a08010caa31ca0104ca391199c02311cc82a754aa8c1100e3426903d115484c200cc9d624501e8118081508a63cf19818e2185044aaba466f2280d408d57b6289094401852820c071195588804425579dab008c4a326a7c5201188e655519a5b17cd1412880349ed8a282510061181044a8b2b5e07b62890944018043484853e346090a6008675612449f15504c200c021a02429af952126add5324801004463aa64ae12011d53404d92140242a6909af42804341d562c6998a8032212595af902ad33c458a14a15220219336381312184a28ef8ce2a1100e336a99c542201867552eab2645022811880531d581c699100a9b2ae38d3074d42202066d520891461390dacc1423046439709500a8b26438d2e050462314e4ce327b570a99240084f428c0912156b2b3891407a0460104663a8b4ce206be289094401942944043328e4285260086752082020e53053a20c40398aa0a32418806455413e48300868090a93e8c50a91010cc9b90690090755235b68c5088071a134b1ca1101034aa9201d5530538a0c40326aa0a2f41880a455213da83326a1100e342a9a45422018674d2e35200111125318eacc8a045023004ea9a12595a8ab99322811408c2019e8a2a336100454848342ae60910980c47518a008ce231538d102ac1060388c9adc684c041328a4022a1100c33a69019d0008889298e15220311925208054848342ae62052a00865458e40a8a010cc9ba002090aa31e78cc489400623a8c5008aa08c864dd00114c1190eac2425490031214730403215424a2c7004661148a3e5014248301c46556244940219947400233944432349560d5ba6649002]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12360 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0xc359d0986a20305fe4221a720f3045061a94028329c101a760528c8030586014a32406359c000b9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12361 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12362 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x8c33d44019ea200d021186c60803430401b18200da111868108c3684401a02200d841006d00705ef4342f581817ad0f06938705ff03c1ad41c35890d1a78060d3c42e567a142f33)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12363 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12364 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] 7 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x2408c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12365 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 1, 0, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12366 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12367 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12368 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12369 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12370 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12371 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12372 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12373 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12374 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12375 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12376 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12377 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12378 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12379 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12380 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12381 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x270b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12382 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x471f2922056290c7ea8823f5e3f126b1f8dbd0e84b607425b23c0cd61d096b8e84ae4723e503715091a09018ca4474623f282f1f9f178fd08b47e585a3f2a2a1331148fd18a47e88523f48291fa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12383 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12384 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12385 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12386 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x13051c49c242e4c147027090b13052649c23dc4c14982708f792002009000fe4c15692707cb93055a0941e684800a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12387 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12388 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12389 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12390 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (79, 0x1ecd46d26587c901817481aa119d08c8ce388a8f0dda469ab620854b0526aa829354e450766a24d750ae06ac57035543815f95c0d5d08062e76413e4109ba9d904e4ec828076413f4022361d904e8ec828280446b3b20979d904b8ec826a73505739a82f1cd4170e6a0ba7e1d3139a82b1f12908e6a0b673505a39a82c9ec5fb0ec82947841443b20a59b81140dc089e74145739a82c1c445fcdc08943732c61b8ac29b0486cd85966519158358c8c1a0832cce27ca67147a32103298c8bbcc24a585f23202e0bc18dc53a46e29fa5b252a17918a96006c854266029231814918615c07fcaa4a625701fe2a92990a48c64a42980519136)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12391 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7ca6453dc6ae567023cf477787a3bf3aedfd7d76fe8cf21dc0783881addbad976fe8aee7bd876b6ccaedfd81d4b594e84c793e294d39d352976fe6abb7f34720d2cb8e11a5b6d010e3846b70b35f37c5211b8db36db46cd6c437da719459042766d55bdb5dbfab35dfaadaab800d55bc25dbfaab49b7e9a2e9dacf6ce1661b70b3063f196c7a8c8298f633f70315d4918aed42bb7f5261b89a9f874c97efc9ec07be75fbf1a9f0f430f89486bb7f5159c093af1bbd976feda7c5c965dbfb62edfd6d72326eb76f145a28112ce04a1629f46af5ac15683e32a81b2d500e6ca60576361d17a4cb4254816f2a30b9a498933a719471042a9ca17d864f0266a1c05849002b49c65234d8ad4a08569904269a9966d24b0aa625856912c65e23732f61b8ad59b04878d8596c94917d),
      (44, 0x4d8872a6c3c3a3421f8961d5b5c9b87c6445222e3c53151c9f8aa17c4558899d09da2fd4b3e7ea59fc486ae1f29919110b507a3bdb401f7461e238f0c70f485b85b401f7421023ab071b7882b2f7a658e5d042aec9964274cb1c64098f89328a47007dd262bb5030dc554fc3a67007dce3e2520bfc191dfe08fce84ee6742773bf52cf5f69eb2f94c89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12392 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5c9baf2ee17fd770c02e84edd7ca646bd1dd4e9cf8d54c6db0a5331d5257c8a6a530c7631333b189a1d8c4a0ec625276311a3b188ca24d981126cbe893664449b311d8c411126cc2893663a3aca3349ad757efcb7457e9d692898d16000680f92d426fd7a03e4bbed3d6a7cfaef3c791d9d322c4e9915a70e4cb365a019b2d014d4a6150067b88033db4019ed4c93d6a649eb08033d19927a6cc53bf25c9c7c55509f96be12ca8ad79f2991d281a6f7a3be444873b24cc47ee84c733e294cb9d359d770bace38479928d49b6da025be290ae387c56da367208520245066ecb63ba62bb511f873b9770bd67c4a3f568418aa01cc2400b3c893739449b9e224dced126e7a89373a4109f59d8c494ec623e89365e3f0e76a24d975126cb91f02a637018715c0db238199d1c0ccf),
      (8, 0xa9ac9d54d64fea2e1b15170e2633f332fdf951770c04bb8600)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12393 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x449b36224d9ad126cd55b7bea3e1e509f16ff2eef7d9793669a2bf27af1b16578a339324f599927ab4c93d2eeef7cebc6c5a5e28cf2a01be4ae06daa807056414adb20a56aea40c57325e5b98b735cc9792e62dcb75205db98b724e1e3d2e0d3e76e6668b73334db138f2d6f6d9697a2bb33d4c4e1e49e70f2533664599b322d3e530a1e8eed4b76ec959c095aedfe4df6a802bc6f5158a3c7be54f1ec872f5632d59b0bf3b578c916b914c6db688b9c44ba36d1fd1986db4cc18f26414c5d6defad6702687c3ca35e377a1f16ff576ff1eb919755bb7932d13f59670262b14fa65dbfcaaa01c1a400c9ef9419aac2240d6111ceb088ee73507a661b6db3063cd90531473505f992a009f0f28a64a80073506139a8305586428e6a0c4b44f9d9929ff2c53e78e6a0c75504ea),
      (63, 0x2ee1739f29856f477445dc2dfe2dda3b13137338799b9b3269e1e186a70f3353664d29b326aa24d9b5126e82893743449ba1224da15726f07007e0b803f023e530a9e8ee71007e0a803f01e1575eb04fcdb827e6e9c3c956053bb0526aae8935d9449aed5fd8bbaface48d250d4a2c06f516037670f3313879999b3268cd993510067a9324f4f9923a015522acaaa12e5550989722f5c5533928b01b94580db9c3c934e1e4a2f4c1808f29922aa83a56defb0f8793e7c5bfa5dc2da5e4d9ad126cd2893668)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12394 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12395 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12396 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (65, 0x1b16372e4439bf1910a786ff33c37f9de23583f0dfe6f82d60dbe4b34de38816e876df6cb189b57d96dabecaee18c576cb185b57d8fd90d37ec59aff5e290dad7c6662b898e80751f563d87a870bfd4385ce9c1e8b2275cd913ae8c89d74e44eb8f2275cf913ae4c89d72e911c8f488e41a34428ce9d3fe80563f22753da01d46ca8b3a654797322753b913a9fc681e7678843f3c421d9d23d1c891f86448f7f36342f9123f2c891f9e60522f2e367d951e5dc891f76448f7b2247c1932542c891f8e448fbf1e3b6b8d0217)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12397 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12398 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x1d37e1be1c3fcf0e1fdb2275d5913aabe8bdf770dfed786ff7fc37fb1e1bfd6f3df9df488e439352c5c9a963644ebb39a4dcfa014a7ca8cb6644ea87227545ca11ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12399 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0309
