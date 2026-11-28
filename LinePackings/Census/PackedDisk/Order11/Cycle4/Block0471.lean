module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0471

private def images : List Nat := [
  0x5826e30aa4441ab155c604d04645629b8c0a208c8c41461853221cb0022c30a6443971151860490453d026bcc0aa8909a664746a05b4c2409b0302aa23a7578048910f1531332323402dc613ea44c6406a84670a6b302882322e02e0615488936628acc0a208c7d00b718532220d98a2c30288229f40458614c8872dc6820409308aa3013718552220b6194400a4e442b012dc60550464df522a5003502338536181441151348024508f8a980918486c1e55d4d20095423e29634d4508137113113880331499c68680048911f453246a28408b0897d4d2508116112f128c0231d19a6a034942045844bc4a3008c7522999aa0122447c54ca248c8cc0b7184c491d3a8170308543008c7452b9d4099b091129e7882b2511e2434e299006629317d0d50091023e4a61aa012a447c52c14c06750898b14c9100242aaf3c40f0091221e2a60a860114c7c533048801214d79e3114e8e4340451c4861804a494f8894e30093a32298bc899d00d508d332880152086bc54011933452b70a20232864cd6e144066508f929066284024a297d62923a9302da61198810090929f5919b5839602246670048812b25305071006ab569989cc200d3aad311394401a756263149193a816e30a2923a7502da61020811a4daacaf14080339955a66281006731754ce292329302dc614c11a288f121a7a0233511e2434e66204024a2a7d6808c9447890d3894e300938b135129c6012346266680048912af5305301994245e95198a100949a62f80aad3026a23932135e605544825941008a444ef94a801222479d4c33982012755a6321360605544724cc40804951517c84fa2151011874c48c9d00f508d278048a10f1530cc40804a4d5179a440090a6d1f180aae3026a2312834942051c46453122e7403d82319ca10093ab1317013561262544e281006731699d04e200cc54d31a1988100907aa55129860128f4c66299006731698d054200cc5452f909460118e8a6756448aa480f408c2a80ce89269629809d5448890f3d0ca200527220d69a481028e22a3132880151c893406510029391068a60332848bd481500454cd14b1c241804531f1a4c483008a649f48b0ca200548224f602745122243ce079152801a81184e200cc5263490a240198a4be9281a481028c229f5341020498453c4861804a3d52880d0408126114f120c02298f95222430c02520a93ccc40804945547c5e4552406a046,
  0xace0613548794d5820409308a79a6a20055821af3494400ab0435f300910a90ef5324400914535e788a8c200d3839693494400aae441a2a2880345cc9a5e4542b2025861350e856622acc08914fac8096184d441f5988ab30052510068d18978a8a200d19b12f5008c8d0537190620048a31f154df48a4809184a6a69161013119cb8524a201e2331359414403c46626b27a880888cc4be92510111198995102011ec544f59204023d8a89c0234275235e850046746a49b50a8d1ea202623312620048931f1551f3a3080888cb48880332887c950008ce9d48d8214f95144040c2434023323424dc85088033248ac14e1228c2026e32e20255e814d8682e4f22a34035023009582053619cb3394400a50436a244dc605144644049c0c2aa90f6890c200d5839731218401a8e5ce267410204984550cc5100293910ad5e4546406a0461218401a707557579152801a8118049b8c2aa9106890a200d273291abc8a848096184242880341cc9540472046a29928c81461851221cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18840 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18841 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (94, 0x539e0029d70014e38f071b8741bee3825731b90170dc7dd0683494320a40171e4e800a738327d62313ea5161cb68b8e9d05869922528f0129477894a3b816180e050921028492814248c005b4e002da80016d1800b680005b42002da207114b00089d00044e000227100113980089c80041e62b15f400107800083c80041e2002d990016cc00089a40041d80e21880710c48a480cc524064292034129030898942c4a40c00801c61180d688c06bc4023da1f0ff90a00d007452383623d0192eb40c9efa0142b3c0a159600224e001125000892c00449a00224c00107105c51700041be0020e10010700500644241d0c100bb50715e5838af301c519e0c282205870e800b870005c3a002e1e04013e81c39c40a15b8022bf0001709800b850005c2c002e15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18842 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x23ae511d107f0e6c4e64d336b361a8a9b0d244e2200e693b3d339bda99cdee0de1fe06c392c3586b21a4f560ce72cc264a1c0c9f54864fa50327bb26535260c9eea038af70c43ea2264b5e310f99094a3b49d08c25f68fd0711029815410c0ab465f68fb2240fc0388a681c442a605514302ad6975eae49d042c1922b40c925f1815478562bea5d7ab72740df0648ab03249724e839c27421197da3f08903c04e839b1fb3ed97da3e88903d64e82071fb413175eae09d04105a36a3158afb164ebd4b275ec428e011fb3ee15a38087ecfb44a2de6251e1c155dc409d0420192ebb0c9efc948b70c2e28ca506ee92740dd864ba98327bdc4e846223af0d838a6dc9a66c44d3363269912134c89494668e49440023af0f1120d9c1c5e940e2bdd2147000fd9f188107e83f67c5),
      (61, 0x695b4e462a229f581e01c45328c54553db4bc0648ac118a8ba4e81850c91541cd7df4e6bef87d607c39afb71cd7db4fac0f28b693545b49a1eda5e4b46d4e5a36a52c9d7c1cd60f0e6b0766757e93613a11eda5d8325d6e88271643bf6a864ba88d2b97e4d33692699b4134c89c1c5e926c2abc3eb03d038bd20e6b07273583839ac1aa1495f104921280265540132c0ac7691002e8a4d336a3f07f99f58f1c9a644c7d63c13db4d99d98488fac78c7d63c03db4db1e5d12cf2a6f47641a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18843 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 4 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (85, 0xcf3c40642b5c3215add9894d865393065aabc8b0df1990adc6c856e14993273215b5190ada6653495630a6d3149d518a726cc25480531c2730151f980a8fa91258c518174afc7255780a308e0b7247049e2ec694172782ab7627e5abc4e2ccf8015e1a7ca955775786a3a94da594a6d1caf0d4859aebdac57b415e1a8aac1296559396aace46d52a94ca6384d529b48294da21224b1ca302f05086f727c0dd11c16e08e093b4e0468a6c27d536217e9655354c9c5ba5954a13281ec9655454b2a9d09927a0586f82953ef44a9f79a4c99281c43780e21bd0610d883086c018435c9524ca13128c25493241003b2200a05498b9f0389d601c4eb20c273506139a24496241004e28e0937)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18844 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18845 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x75ac023ad5f7dd6afc0da273d6d13fa934b7bdd6b046e85476742a3bb688779d0a8c2e854626d13f93a152c1d0a962e8548b742a463489c21a44e12d721cc6910cab488659a44328d220016910013488001a44e08d22705691380b489c09a44320d22191690ffe3487ff5ae4fcad221486910a4b48851da43f94d21fcb690fe4b487e69a43f36d227886913c4b489e09a44f06d22781738ba739c5c3dc8395ed80e96738ba439c5c21c8395cd80e95738b9039c5c59c83a72d811866887edb443f69a22094d1101f68881039c5c69a22054e71751738b8a39072c1b01d2ee41d3b6c08ca3443fbda22138e316b5718b4738068e1b81486e01a5d6e058d37c2a3dbe162edc0b196d13f9b442e91a44006d81a526b93f33546c65a44294d51b77690fe63546c59a44f08d10bae),
      (42, 0xc0aa04eb58c06b90e41815449e2d176d721da302a8dbcdea79ae43aeeb5a5b75ad2e3ad6929d6b496f168d578b46b168da88b275eeda214c6b901535c8131ae408eeb580775ac043ad5f8dd6afc8da21b46d10f0128b78de2d172d727e82916dfbbdc4a9ae4faa4d335f269911b689e4dda5b8a4d2dec2519a1bad62f9ae5026eb5803)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18846 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x2876d3e02c4a0014b8f80b157f0d33be02c45fa353afb1a8c7c058a3d80109ea1580f50ac2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18847 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 0, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18848 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 8, 7, 5, 0, 5, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x11423058f903847c82f63e41671f21ec2699b3c7ca5449a5be51d37de2696d5468b9523036191423a08a1c92428a8361455331616a78a11ad44c7dd6263f17131f858514fd428a8322044d11020eb8405b8c202aa210155d0c1f99870d414309e1e1454a5080ac3818568c0c2dda0e1177030a1d820536c10293208149d030a7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18849 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 7, 5, 0, 5, 6, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18850 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 0, 5, 6, 6, 3, 1, 0, 1] 9 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0x12625589312b2484a7ea4253f7252e4d90952a488b6aa445b53212a52)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18851 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 6, 3, 1, 0, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18852 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 3, 1, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18853 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 1, 5, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18854 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 1, 5, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18855 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 1, 5, 6, 6, 3, 1, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18856 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 1, 5, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18857 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 6, 6, 3, 1, 0, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18858 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18859 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18860 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 6, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18861 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18862 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18863 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18864 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x4d4b71e644bc12d1fdf9585c84c03d665617112f1208968fd34b47e96561719280a6f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18865 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18866 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18867 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18868 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x29a66c1400d1aa006cb4f8cd82801b594b5467a5aa46d21609290afc34858059787d74ec4c0e8c11834408bda104ab50025868012d73e2df09f16f6cf0b71e7625e1390c769b09d24b49f2e5a4f992f0f51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18869 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x534b7b6642dc12d2162940538d3d6016801a0d4b5478a5aa5952160265e1cf94608c4a2046150025e65a4e1b2d270b97873dca023c28814314f57e1a006c44b49c325e1ccb440a2d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18870 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18871 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18872 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18873 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 6, 6, 3, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18874 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18875 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 6, 6, 6, 3, 1, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18876 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 6, 3, 1, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18877 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 6, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x2b618f15b0c72ac046e55c4abaae2559540c20a805465482a26a41511500a9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18878 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 6, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18879 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 6, 6, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x2ce40e96720c1b3905bd9c87c2ce4457672227b3948bd9ca442d25883652717b6256fdb12bb6d895f3652710b511cd59c8ef6ce4773673986b39cbf5a4e86ece7305652711b19b7d5806d1ac03691601b47b00da7d806d26c036a15c0bb3ae05de57c7dcabe3f135f1f83ae05d1d702e9ab8174b5c0baa)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0471
