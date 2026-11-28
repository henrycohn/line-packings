module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1298

private def images : List Nat := [
  0x4098e012975c0d2859cc010d3a28481298e01115bc0d2011d58584b6c8c81225001957ab88c01a541208f8d94c01196128d17d1127005322af13d58950810612b24bae7100cf522cd2c693011d0119576c914008d5239574cd911009142a933becd0080e512704b2a7232345580f9204601a12120977d14c01194128d77c91025a325500f6a046239378540b6c8c210091b29133be8d10093531153c6cf00913558913d58e9d582b2a20321e564eae0104bbc0c8646750104bbb8c864682202ca419d3711358580b6c8c2008d0611524baf5991357580b6c0c2b82af3484d2c50a0588650a90921af201c964ecb19e34230107592695563646c22026a419d571010add269356323274558117a0467566c010d1b28486100ab526243e2712910202d271995612ca00a147a0d28196d95c057d10273206202d24095434a0e101156115654ec8609d430090008ce512904b2d31014f322512b6970088e3428c4de4b0089533a4c4de0b3220e102566115461274558117a046732c6202904095233a1200997a208a34248009d4b288c64dc6202d040954646c62028e409521291220194819d723010ab92695d63008d0611524bad51214c302567121534a0e10116611542301274126a5d6362ab0238579180810115628933ddd083a46201944095675606201924095683ac6201924095474ec6201904095413114201d691a0bb3a0620192409540289011a8ebc90d0408a30aeca224f1410a302d4611d3b12325500f6a0461490a30216611d5254106392695d630408a30a4cb228f992345580f6a0460584a71268a32279c6c22018a419d555a2c01053ab8c864ec2201ca41a15a21ed95c455c0c062a6e01055bc0c8b2a2f450456c8c0b9233650095b8c2baa2f450456c8c00508650a4e821b75326e01055b40c85326e01055bc0c855a2f450456c8c0011d453051bc90622a3365809ab8c201192128d7ac10e451ed95c455c0c08da62a29e0321a59228d858455b8c09228d85c455b8c063a76010d1a2848742ac010d3b284855222bc9e0321a5011c6509909229610088950d66ae0e6115375809ac0c2b3a6c010d1a28486caef450c58a84071009b4d8b19e3424d95758095c0c2936ef450c58a840ab262201ca41a1775a66201904095465a262028e4095271a0c10256511149b095758095c0c273266202d040954b31d4010d192848b3a0c010d3a2848011c2a32c642a5101186b3a62442ab5090c302547121681a4e101166115401186742a244aeb2004c758ca4d612941c6201944095610092341885ddd583aa6201924095620053658ca4d5d0bc493650095b8c2bb64f450c58a840,
  0x73262202aa41a179b222202aa419d703262201ca41a159b222202ca419d530814449aa8dde5010d250a976a1f10104881af47c9abacd8e0104bbc0c864dd50104bbc0c89c5950104bbb8c801048b2a326d1e7b45930104bab8c89d5c62019040956bc5930104bab8c8202a974d8b19e3601297128d17b512012d4128d17b512bc542ac9e0321a501277340556bd0a8cd96010cfa28489d5cc010d1b2848b500440a2e62a67b300650a32a21e59a584bd220129e7aa5c4b326012a2765090101569190f1215601213ab0ce1214c01255bb8d065a34010cf9284875994010d19284875a6c010d1a284882cc0bc9a41228f55a6e13115810062018983a471aef465890101559190f0184a23213ad9c91291020296719930188c12a568d10f341cc102565111434112009d7a288c12154012179b0ce1214c01256ab8d074196010d3a2848010d2509977a2910184a712169b2a91291220197819d58d8ada3d035c8c0302cb9508d1a60e35804a496c7412312004532b283ae7008d0239574d593010d050a976a24f0104871ab26c2eb008ce512934b2d10088c33a554de0b849cc010d5b284801048819d46caeba4542bc9e0321a50088e341155de4daae06bc9a0121e512216019559b88c012171194d7c914012121194d7d1160115430a0f6a257202a9732071aef2011d7119556c11212004b2a70732a7009d7512704b2a710155232133ddc90104862a747da270104855a326d1e70388a30af49220d0388a30a16a224d0584861232a29e700af1550874cd8ebd006509f0921a501271658477d148102d3239493c59401a571208f8d14c102ef3494d2c514a5806509f0921a5012757584b6c0c800af53408b4cdcc102d1231133bd54020ce10254611510028f128d12b51200af3338954c58a00af14508f3cd4c012325500f6a04604542ac9e0321a505006509f0921a500893abaf13a56d0105271af46c16900891ab2ef3cd2b01052b21f05d1a701189bc68b19df2011c9bd6071adb2008cdbc2af2ad33052d11208f3cd4c032d1128d32bd1404095131173cd4f04d8e0104bac0c854d8e01055bc0c8bcd8e0104bac0c8b4d8e0104bac0c801054b22325b5e72400860ab67aa67b4dcc010d1a284801054819cd5cae90105271aad5c2e901854229d19d98920189756071aef21291201997ac08e01854229d28d9890105061ab25bae912812419f0bd1a500895332134ddcb0189412a167c90d711378540b6c8c201052719945c2e900895339135de0db4d82a2a20321e501054522326d9e72313574c0bbc0c2011d3658478d1489880e512b04b2e724d377540b6c0c2042e9754833cd8a,
  0x89275658095b8c28d9930104bab8c89b9950104bbc0c8b094820192819d58b2750104bbb8c8bb2330104bab8c803089bce8b19e2fa008650af0921afa900c9b92ab44e3b008650a90921af9b236010cfa2848aba6c010d1b284870082b42aa41a4d02855232133ddc9900c440a8e62ad160948201d491a179090a30216611d56008650ad09228fb880a919eca2225052cf128d12b512252325580f6a04698082b3aaa41a0d9a982bd220321e5b804481aaa63a6930816921aa8d1e5100ce512d54b27101189b3a071aeb2710169b12aa44e36009011955bc90f3004a712b68b2697008a30a16a224d30816429ec9d22511815941ae4dd65008cd9228b2bef18cd950104bbb8c804aef3504d2c50a04ec9654871add005a6f550512b50670082b326642a91742c6201924095498082b322642a8f88086b326243aab0118a30a147a25764e22202ca419d565662201ca41a1764ee2201ca41a15646e22028a419d3610149dd2a7c4e3646e22026a419d5610148dd2a93ce31009145a933bdab64666202ce4095474ea6201904095612acc01113ab8d064e22202aa419d71008f45a513b68b10091559133be8d9bac6201904095411017756706ad2730056229d48cd899b2c2201ca41a151181585dae9a565110176562e5a667008cd44acb2be9101189756071aef23009412a568bd0d1009733a554ae0d10097341155b64f231337580bac0c2239358580b6c8c224d357580b6c0c2b32222026a419d5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x32d2800f399)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x11c5de06a2ef0314ef825a01012d3be08e2ef8311bec25a7800f9d8807cec103e75d81da07e0ed3c908e2f303ef6041f7b040fbd8907dec503ef5f4201fb40fb1a007d8c8010ac041da0700ed3c70150ec035191418a8560be74a053180827c60c10b5ce07713103b89781ad1100bc50e03df8b01efc60106a7007c23c029896)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (23, 0x7917983aa7921d503f0ea395080a2a43e51581e46510eaa22073a02037bdea1a38eb0cdd78066ec3c33467c18464b0bf9e005fce682cdd7a1372540adeb8056c5e829e736137253)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (11, 0xa3c9084cbf4427f24b132fde8959ec443e138249bf311a2cc888db3843dae221ed70)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x18b280089005461c8b22f709d16f92a0b900505be4242c725615ccb48ae65a854e47229e2fa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (84, 0x2cbaff11db5b4b0effa4f523b21ba3e95fe1e4adbd7e4dd34e2647ec12f77d097b7ca4ad01e24e2e387940483abefe1d5f85243b9b91db60c8cf02245f1a92aadf090dd1dc86e8ec54788520fc331038a0c7fbf0e3ee1141ee9dd14dda448edf685376f822f85c949d1c8a4e8d851c4ff285a621395dfc9caefc4e578027a91e1395ed89caf6e4e579b26e9a79323f4c97bbec4bdbe725680f92717203c8e161d554a0eaaa7121dce08ed54646781322f8d51116ba086e7d24373e8217c3e907e13481c50c3fdf8a1f708a8f74ef078f06c3bdee31c5ed28ebaf9872b60636c19e1ab7c50d18284717b4c37481d1ba40e0db06806ada0a3460a21977ad8cbbd6466a19432efad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x606e7a2fb6cf9798b24b6a07c5d6dc42eb7d8171571cb68e525aea4e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0xcfc98a476fbf34791e99f8ba0ccc58830e3cf17b84f197c3245be3d264784331f27198f9390c5e71261f0fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x4e3a94a6de0fd350a6c99f0af40f3081a7d26931e2b697f15e4bf8aea5fc588c0ddac96b9374afc1fa514ded13ae8089d74a49a27ca33d1a923edee8f70b948fb48a4d13fd2469888cf46c467a39247dbe121df688840ad467a3ea2922d91ee16a8ef648441c82a2102bd19e8ee8cf47143f1aca3bdb211a3b8e8cf47a45cee3a21028c9caf6a8a48b444f56fa27ab951071f48840a54379a221bcd150fc63886f33d42dd26a131fccfca90a83780041b8671f97b9504ef6e6dd75840e7139f9520d00beda7778453ffc1b1f97b8cfbe3d27778433e78649eddcb4f5b748796f0d35b8119e3ddc8eef08c6af26b361b279adc0d8ede63675e63d3a1f2c9cce934e40af469f52338a7999c32d24ded13a5c577237241c9715e98dbd5d46c34d235b7fa9a7d25cd5c00a69f498),
      (12, 0x52774fa5fc25946751ea2b8cf4b607d286782d40c6d29fefb04f21ce267c2a500beb69df77c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0xf2384b1b48d990c2741d554d636931b1b48e98ee2c6c471a663693231b49898da476c6d2376238d4b11c65d88e34ec4719663691cb1b48d58be250c471982071428ff7e21867a427b4153616d79b078245867b4a7b419e616d81b07828580d7ccbfef8a5f53af1d6dd9d7d958475d18c5f53891d6dc557d956275d1795eb935af1ddc977f08cbaf0235d781b2e6d93d704ebcb84ac25b9bb3add4631704eba37481b5b9bb1add46216d6e4ab6b7215b5b91adadc7d099b1284cd8b5afb78ad3c3e966c9d2b364e836eebf9b7760164be4ab25f245937adac9bd65639a58714f4b4266dca1336ed61e712aff0fe577271abb93915a7b78ad3dba561b92ab0dc85560adca5853e55029f29614f5522f34a91799545ccbaa2e659512278a8913b5381c2a9c0e194d07d2a5853c),
      (96, 0x47b8d492f6f85cbebfce4f7372568090794079aabd7ec862830eafc3b8d171dc4a69c7e611470a9dd1556f94aabbe8e078796f7a3eb7fe215bde8eece78666f7a3b377dff521dadadcf8114876c18ff7e147fbefedb75dd6a6c52b1dc591a7eeaa4f52376dbc39b5be1e59ff0d6da58a56d2c6915b7af1b21fb2d8d23747b8cb92f6f8dafebbad6f7202568080794041aabd78c862810eafc2349dc81a9b1a4c7716569fbab917c65caab7c6d27879683c35b45e215a0f0d4cff86a673c34b17c5919aeeaac5f16566bbab9038a047fbf08ca764866645b32d8d6594ed9045f0b5293a3e949d1dca4e8e2c9c0ad64e057b26e4158da4c2c6d232272bbe9395df09ea470c6d233272bda1395ecd8da4624e579a272bcc9323f558da46089eb1025edf331b48bc9cd6164ad013),
      (20, 0x2647ebb6348cd13af6865d67f44ebdd2275eec95a0281e47116aaa3132184f03aaaa0445ae6747c39b9fe1e59cf0cae6f7fc6e7c080ff7e25b21fb0d8d23b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (15, 0x181b6a4c0dd30606e9578b7f4bc5bdb5e0dbacef6ddc38a4299c52151dda6aaede7567622d73ad4e25d4eef8e9f529)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (19, 0x19f93cdf5d6c8f96eae347919bdfc361edc940f8f21c33f1783dfc239efe120f6e49e7af2d53cb8b0940c664f4e2c94ff6e23cf40f9e5c66498f15c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (49, 0x10b715e85b84b43b4dee1add3f0cc25685b8aec2dc58a1587390938cf845f3840b61ac26e48efe64c509b91ec1fbefe0cd6c8fe64f309b919c13baba0b751e5c597b7e326484dc93a09dcd503c86f09b84dbf98b2826e15302d87180e50304dc2ad00bedcfe62e87fb84f4018b10f5babcff70907fb8473f98bc1fa0a6c1370af38a61017165f8dc9274fc62eb3570191a7d1e4d3e8f0fb41c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (45, 0x11d6b998eb631475ae4a22c9f8796e3588b25046dc8722a81f503e30b37b404c71925636e43d1763698c78adc5d8cca34e2b91a715b81f156463c40632c64918f1048bb16145b8cca2dc6d316e2a48b7181c53179227a79114c5ae89e9c4c54e4de298bcb13d3ca8a62d7c4f4e2a25c79f1164fa3cb780445927a1ecb55101e0b38a60d1bda224b8b2df0f6546)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 9 239 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (72, 0xa1f27e4dbb8d68dc58945f09e9caeaf5118f3e87c9f536ef00a171b4d05c56e7fdfd340edd69ff7b6cfbb77203c87701e43c9ff79acfbb7767a8bc93c53c89db864cebe10e72b7493871e99bfb96cdbbc3664c9c7357389985ede4c9939268e1fd30bdba99a42accd215a617a713264ab98f9afcc2f4de57d7332beb92979f384b9095a59dc892cee7a96f6cfcb3b6a659dd2b2cee9896776b4b3b64659dcad2cee5895f6314aaf96652cc7b28731b93e19949b07064bc594ff70d8372499c93d28826e49723f23f91384e407262243e19d20dee58ff274c7f93a23c8bc31e45e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x28f2d9040e122)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1298
