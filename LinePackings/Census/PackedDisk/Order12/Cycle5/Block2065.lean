module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2065

private def images : List Nat := [
  0xbd4488100b9b8cca024813eec3416555c489100dac0ce9020815eac339659500452051b30cea4a3660d203396548dd565e0a200d22022a9d9f548cedbca3460d203396554448a100dbc8cebbc0452053a30d0012377d26d38d2b5440462055bb8d2a3c0452053b30d05440462055b38d2a3c489100bbc0cca46f251de0121a5120803515674d91128c02491575e0d9c6b660d20339659a6b670d60341a5202aa9b99138d3748dd7855923008abc67460d203396553048b10117d0d22018a9bab138d372026a8b2af38d3750994b80879a5d0120c024a1565dcb3384025a145490d128c0249167560d30250b890b695f4120c024a16655cb53048a100fbc8d010248a1a0f695776280472055bc0d29d994880833bd48a480452051b30cea28489100dbc0cebc8488100bab8cc950488100bbb8cc14880321557599135440241166494f3544023a165490d502768918f38d353584023a145490d702b699a03595a8150c022213659cb0480452051a30ce15480341166494f15880341146494f65257880833bd484ceb670d60341a5101446229389df7bc6b251de0121a58cef451de0121a50308ab18517d1120280462053ab8d08de7460d203396512154b80878cd8e341d6a88099b08a12a48a00c56de0e349d0b8809ab08a029c4608c9ade1214112b80877d14c1200685153b388c71ad0a80834cd8a32212b880bab88c028489100dac0ce3010254257795b5011ccb08c9aae121020672255595b71200684955b388c0184883095bbd520304672895b41123200254a17a308e1480682155b388c12152b9811a308e0308aa184fbc9100280462053a38d034a16a880b4b88c83804648d5b284815d54880874cd8e34dd6a80456c10a15d10a80c55cdcc75596980833c54815d54998114b08e4bab680d60349a555848a100f6c8d0155d6980c54c58a9b2f451e20121e50588aa184f6c9105580462053ab8d05300472055bc0d2b280462053ab8d033840256165490d64e96880833bd4864e97880833bd489b2b670d20341650304672895bc112b4d94880833bd489d596880833bd480110235e5472e0d10248852ee595a70098455a9279e2904d94880833bd4815510b80877c94c14954b80878a58ea48488100bbb8cc33840242565510d33a50b80456d10a33a16a80456c90a5300472055b40d234040249166514f34112b80457d14c12212b80c55d5cc12912b80c56d60e3560eb80456c90a15208900c55ddcc35510b80457c94c038468114dbc9140508a9184dbc10e95c0452051a30ce5500462053b38d0a280462053b38d0550489100dbc0ce95c488100bab8cc048488100bab8cc,
  0x7188014d9045156809c602ea8232d37d00452053b30d0782aa2466665d23b026a23e2665523bc80452051a30ce201eab4e28a34e365944046861224f338402424c55914659c402662342ab3384025e0c55112128c02490c7561710208956ea79da564d44046c61228f120c025e0a64dd5b022c2566853ce3b50489100d5c0ce5018474ea685d230122a9d9f548ced8a80462055bb8d21020675eac9a5656ca8813ec60115100a48852ee595a79b1c4026a2342ebab9840266612ad173204026a234aeba3144046e61224fb3144046861224fbb64813e86011519368813ec6011519b144046c61228f0110235e9092daf120803595075593128c02510e85e4dbd1cb1ca074b08058e17955c83008c010c2459d26ae15010c243a146ae575099698087aa5d0120c02524c75e0b010c2431d492e1700984519d19a6b7a58489100d5c0ce101c685ab26956975a93480833c58a859d5480833cd8a3010254254795b7a5dd33a9834c080b51d33a9834c0801480682157ab88c1020674915595b71010684955695f70104a938d7ab510011cca88c9bae12a8e1692dc83008c35c02441d2a288c028c2411cd95e1515c803490e6515134257680457d10a12254680c55de0e34914780458d94c85dd5480833cd8a854d2b900d7a04a355d6988098b08a15d12680c55d60e756d3480833c58a058d27a84d2c514059d5588c92b6123200254a14b308e12154b98119b08e348402510e659518950fb4d543004c6104035952a3d1115148b18119b08e90206752ec48d6534002459d2a288c652d3480871add00194243894b4593659d5480871ae120104a940d4bbd0d010c2459d49360ba5c489100d5c0ce0110235e8e82e4d15d12780878d14c34802441d4b288cab6d032e62011c90120ea88c9bae4dbbe4a146860118935dd0a88099b08a93e8a146c601189339020424c22a973388014d9045156011c6146d2436ab340801399245156a327670d20341657d0489100bbc0cc7dc489100bac0ccb0e154b1c55c8c071880155924595170206156ea449a5809c6056ca23269acd96880833bd48bd0489100d5c0ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 1, 0, 0, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x287244275cfc26091003add4038f9703aecf03add30587ee038f9503900e21b3711235b525d56c25d56b23cef225d57025d56225d57225d56f25d57125d56125d56e25d56d23b26622c45c25d56425d56625d56725d565240a1123b08d22c41422c43c21b37020252b1f26fb1e26f51d3d6c1d3d711d3d751d3d721d3d761d3d771c89ee1b26e51a2a2419936518991e17a6c8160234024e4e0230eb1587710230d114a5a6021074038f96130ba51235d211b6eb10a6f604ccb804cc970fdc790e6ec60deecd0c2b890b687f024cad024e82024d1f022d6404ad8f02312b05888c020f50048f770aa7ff0929ed08e84b07ce4506061804ac940230cb0231af03aece0587ed048e7502106903900d0210ad01099b0109a601099a0109a1000088),
      (23, 0x10995f0c4c640de4df024d8e03aecc0587f803900b1e195e2a40172a401a2f70ea2e6cfa2870f12a370c275d5521b36f2dc6f62c92532b45da024e101e19612a401c29d3cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4519654b651e4b64e24b6520451aee275d5421b35503aea1039003130a7e03ae9f03900121b35648cc2d48cc2e48cc3148cc3348cc3248cc3448cc2f48cc3038b14b4a288149c85f49c85e1c8a7f48d0d748d0d648d0d8470d2c4682c54513324513334516a14516a24516a3024e9b44cd2a0231f503ae9d038ffe0210d0130ba403aea0039002130a7d41403b433bf7425b3b0df1c039902f0b5393024e6c024d09023111413de340bde30df3b2024e470605fb024e96024e4c024d343f8c530231ec0230e53e532d3d65bb3589c43c71af335ab532d3563109b83b02973b00ab00008011b78f10a7a70fdc773a6de139af680b688f024e81024d1e38ae8903ae9e0390003752ad36f5c435898c34f106335ab432d2203109b13082833080a0),
      (12, 0x24dbe03ae9c038ffd130a7f10998a0c4d910de4ed024d8d03ae9b038ffc4c18d7451964)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x69c50e681aed5fab1767625666bed823b41b659df920252049c85c49c85d1235b123cf6648d0da5fae1e48d0d95d1cf26224e804ccff64d8721235cd04ce610e6ec563b2ef5e5c8404b1031235cc04cc950e6ec4024ca404ad8c048f73024cc004ad4e048f315709536224eb04ccfd61e88a1235d004ce5f60ee545fae225e5c805d30080587ef04af3204902801099723afde23b3a921b0975cc44d5cc44623b3de23b3a85b26e45b26e35b26e203ac9b5931ae5931ad592f6304af315a8988038e7a5910ac59102a5910ab04902758099e570bb8570bb7564e495630dd53bc785630dc51c74404b0de54252704ce4255684750a83154252653bcc553bcbb50a8305224ed51c74651c74550a8354f806e4f806c4f806d4e071d4e071c4d0714),
      (70, 0x6fc86a6e2f8704cd2604ce8d592f8204b1de5a8b6f5910400490cc04ccb6022d5f058888020f47570a806e4d2404ce8c592f6204b1dd5a8b6e5910290490cb6224bf04cd006de89b12358f04ce620e6ebe63b03e5e5c8c04b10412358e04cc960e6ebd024ca504ad8d048f74024cc104ad4f048f3257095469c38604ad4d048f3001090f6224c004ccfe61e87712359004ce600e6ebf5fab125e5c8704b10212358d69c3f369c3eb66c2b104ad8b048f726c1b0c6c1d6f6c1d702024cb23cf3c6b639712358912358823cf676ac0e70e6ebc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0x7a13057934ff728ce7719127700d1973ba5c76398276112c700cfd71b966719109728cc2728cc0728cc1758c001a27e4781dde700d1b700d1a728c0e73ba4177130476396f728c87761119700cfa758bd671b94e728c867190f4700d13728cb6748aad73ba4273ba4e1b273c1b273b71b94f71b957728c887190f5728cb57190fb700d1f700d25728cc5728cb973ba5d73ba4f1a2a6a6e25aa1a2a691b273d71b98071b967728ce871912871910a71b958728cb87190fc700d1d700d28700d1c700d26)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0x6e202e8c2ea2728cf971912b700d3a8b97a18a1f31899c9f022d650588dc020f510109d2882d3c870d2d860c10813169870d32860c1173ba471b2d2671b953728ca07190f8700d3585b994763994761138700cff71b9457190ef728c9e728c9c728c9d23b09e22c45284b3f61b2c8f1b2c8e04acaf0231b0022f647b8a54048e800210ae02102b0109cf130bb9833113832cbe021075130ba682ad7b02106a038fbc038fba038fbb23ae00813088813089802e5e0109dd130bbb130bbc5809ba7f06e87e9bad7c93927d0ea60109237c9393048e477b8a577b8a557b8a5623ade20109dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xae3ccbad0c41ad0c40ad0c3bacc01bab5c74aaf259024d7c03aec1a564de2e6cfba972582f70f02e6cfc9ef81da8ead7275d5121b366024e32a73bf5a653b4024e05a564e0a4e0f129d3cd9cf6dc275cf8a38f2c03adcc03aec903adca21b36a92bf56a2f075a1d58623ceef22ddaaa075019f78472e6cfd9ef81e275ca1275df2275d1b23b26322c45b9ddd8a22dd849cf73b275d93240a0d23b08c22c41322c43b21b3699bbb253751ff9ae86523ce1623cdcd99db5398f3be98f3bf9751f71c89ed96317e952e51949b8418991f17a7224682a2938c5403adcb92bf54414183433d7404cc920fdc7891e6ad8d66a990c3018f66a2024ca9024e7c024d1904ad860231268e3dcb40bcab8d66a807ce4406061204ac920230c60231aa03aec8),
      (96, 0x92bf1504ce598d669cbe331a5e5c7fbdb00404af2e23afdb23b3a521b0965cc44c5cc44523b3dd23b3a421ae14bc3335bb27d203ac985931a95931a8592f6004af2d024db603ae8bacc02aab5d66aaf25a024d7a03ae8aba64a82e6cf6b9723a2f70ee2e6cf7b7f388a8eaec275d5021b34f03ae9203ae9021b351b86d50a1d5d822dda8b86df42e6cf8b7f36d275df1275d1a38b14d4a28793752aeb6f3701c8a7ea2f120b55bc5a1de76470d2b4682c43752919ae866b4a513b3e738b24652024d3c03ae8c03ae91414160433d450fdc768d6694b1b3cb8f668e024e7b024d1838ae8e03ae8f3752af8f668f35898a8d6695335ab632d2213109b0308282afbb4004ce3fb0f395ae3cc1afbb3d53bcc753bcbd53bca3afbb3f04ce3e8d62af),
      (76, 0x23cf4823b3f904cd25592f5f9bbaf004ccfac5f3c092bf1804ce5cc474aabfc3ef5e5c8b04b0fd92bf0e04cc91c3f39a024ca304ad839bbaf204ccf8b6f37d92bf1a04ce5ab6f381c142b65e5c8604b0fb92bf0f69c3f469c3ec66c2b404ad819bbaea6ab93069c4e49bbaf323cf39b6f38e92bf1492bf1023cf636ac0e8b6f39269c50fc222f8c142b967625566beda23b418659dfc9bbaec23cf38b6f37692bf1223cf62b6f377be33036762535d1cee9bbaee04ccf9c0e03992bf1604ce5b8d62aebfc3ff5e5c8304b0fc92bf0d04cc908d62ad024ca204ad829bbaed04ccf78d669d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xc7b48c73ba5971b96473b9f1781ddf73ba3e73b9b271b94a73ba4073ba4b73b9b473b9b871b94b71b95573ba5b73ba4d73b9f3c6363373b9c573b9ba71b96571b956)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0xd41df4d3b9c703af4b21afe021b3ae22c44821b3add2ad0bd12b9403af4ad094f5433ffdab5c73cf6cc4024d8103aed1a564322e6d10cf6f7ccf6f212e6d12cf6f20a8eac6275d5321b375024e35a73c09a653ae024e08a56434a4e0f029d3cbcf6f1d275cf9a38f6f03adda03aed403add821b37aa2f082a1d58422ddaccd735ccee9c7cee9cb275df5275d1e22c45e9ddd8c22dd86cd735b275d95240a0e22c43e22c41621b3793751fc9ae98c22dcf098f3d49751fc1c89f04682a4938c5003add9c923f0cca243c923efc923f1cba255ca2268c923eeca2267c923edc923e3c923e2c923e4c923e10606130231ac0230c8c8ab7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 6 55 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xc62c4823ce1894ae3573ba5f73ba5273b9bcd9af8fd9a39f73ba50e09e20dfa23ede389523cef6dd6724275ca323b26a23b08fdc298323cdd2dbe8f6962f26da13ffd9af88d9af9ac92fb6c92fb504ad93d9a39e73ba0073b9f9d8cda6952e4f952e4ed3b9f4d3b9f673ba4673b9b671b950859138d790ef23b09b22c45021b3e423ae17d6333604acaa0231ab022f6122c42f0230c7802e52d3b9ead3b9dad3b9ecd3b9dc23ae19d6333423ae0cd6333322c425d541050230c50230c4802e4c802e4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 4, 1, 0, 0, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0xe6a8e9e48c1423ae02d6333ae6a978010a85e186f1e58f7284b864e48c1284b865e48c1323ae20d63337010a9422c42b0230cae2181fe31dd97d0eb5010956e2181d048e457b8a4c7b8a487b8a4a23adff23ade0d63338d63339802e5b010aa1010a9fe186f023b0767d2cee7d0eb601095704ac72048e467b8a4d7b8a497b8a4b23ade1010aa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 0, 5, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 4, 1, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2065
