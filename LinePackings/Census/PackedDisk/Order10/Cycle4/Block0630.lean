module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0630

private def images : List Nat := [
  0x11e81299289c047a04a64e276cc02545e74924a7c502200cd8a192509e6010c82004a83e4c8a193509e6011d31008c49e2a009b032152795921008a89de86c17371902011b20091179d4414080339ab9a6006c8c22290f03902341935944e200cc82e69901a81188e82e6c1008a89de86c802545e74918a8cd02200cf5c19371902010cc1008a8c9e8924046446b71850200ce5cd2c0466c225e71ae604c5c412987041c61224d2ac4a3008c8cd2e34880121af8a9c661002921518a40474c6b699c9012131ada634080121b27aa2a7c902200cd9a9f140880334028b08a449e704c46835657a0092327119dea3340254df1491e28c90a01187024047446b6984b019d34c584029f1408803344a718048a593041c6121a55ccd0200486be4a5b5d381902012004cdc412987121c60124a6444a81804931c96240474c6b81a29011931adc6024046446b7184e200cc4c64a144803312f9280b119d32b608120c0229f0930047184854a0d13880331738a62c5cdc620048012061214f6cc0471848541b3609c4019105ce226100643973909840190e5c4027100643571002081188c72c026100643971144066492f510cc1008a9c5e83208012a4f8b1120095179d8400a703214f2b6130090f69d448480243da75104a718049313154802645e74904a3008c9452e6acd09b869200d0200489b5ea120803424d5b8ce508049b13184c0253da74900692848834af339420124c4c6065c9cc0112314880341ab4b9c09c0c22290d041023366b2bc50200ce9ad2c14c0663d714914271006436139c00243da7511c661002821528480253da7491428100643db3502481188e835f112a4c3a48001a6e834482ad4271006441b38bc04548ed408ce009106c94493c04540ed408ce408048b15282cce9b069200cc1008a8be48338801226d82848200ce82e6c128c0232299ba0f1224a3b08014080339699b04e200cc9a62a34002449af51191011523bd02509840191074e4082046231cb011c61214d84df11224a3b08000984520cf94406611d01224b03c04540ed408026100642dd10400243da7510483008a7c64c120c022a0f9304a3008c4464e011861215074e0e5cd8640804,
  0x12703098a43c049b8c262910730698c80451cce510029c10d5440464869719f1011521a58633880121b3829f1011931a5660126e30a0a4360f011521a586121860126f54048618049b9500124c30a0a438516180472152121c401a0d5cc808cd8a121e7202326284879c486100682dd3012481198e82e4d0091179d441214401a0e64c486100682dd2012081198e5cc4861006839731214401a0e6480482046531d38196d9b80448d931008a89de82012c74cd058c807c552121a72022c5484879c804c59333963201f25404869d027c24a0118754a2c2010233804408ce6466b8ad9271902010029b08a43cf112080339738b048200cc74a2a0110233151939519b080408ce201337304a89c049c5c65090d1298401a0874d9192880718487266c2020612a2b3366e1a4803398400a08549cb9a4808184c71802441b2510487180482992339020124c5404a71006821b364e29201c612a4c011503bd0293c48828ec20192828807184874950409a60122b33a4c1a4801298401a08749d3541026980433942012696460e1008c49e6a011337315138e461ae0e01189339820126b4c4ce408049b15132080129f19b212100cf5b4a82022a120d26bc044c1cc54ce3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25200 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 0, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25201 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x172f4425390c4a722894e441912a83225404a713094e28129c4e304d505cbc50b9789172fca2c2b48564c58a1a1c0d39042769ec385b3894e46110b2e2006dc3e55d870b630d1fd41a41003254c05814f0b02a01605602a78804e0ed08308e0ec6d4198f602f1aa0485f807087c02b36014fba0101400202a402b3700566b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25202 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x2cc070697c8c7b38f1025a22dae7a435d0cd2f9119ee23204b701a7048cadee0c12e83150661a703cc27fb17ab930d38f23d9c6cb301b97180c1ece34388294b77571660362b301055bb607105e869c100e1ef61c3dd0387b30d86551b0ca21c48d83891907122e1a8fd41c3dbc6c5158714102949684c6c4838a0593e1ce28362a4f568c987a7870f6b0d20761c3d843481c86903d0c9534192a483254986903f0c952a1a40f8942f607139a0e27284884c890aba1221641fa986362ef08b35b91c8f81b0df21c491c389209166fe204b5a40590c86ba29025bd1fa9741a73443485f069c310d20da1a73303485b0f67081c4162384ae474ff30e20cb1c25861c3c34387840d866d0e24501c48946a3de0d47ae),
      (40, 0xd38161c3df4387bd070f6a1b14703628b038a1107141a1b14441c50246096f0f684d0d38121a7034e8644984b9439d47e1a71bc34e3a87141d0e28281c5010d2f8d0f6853244236697c64e34bf1221461b14663628947b42a1ba8323691e66b24786c36d0d86d50e24ac1c4944389260f671f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25203 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 3 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (26, 0x10c160a182c243058884048d08093a101220aa4564096ac812de0e20af1c41901c48890493d864aec401014802024fc3f0064aed3f0fc60ec584f99261ef1c93c630678c618ec00a03b147)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25204 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25205 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4dc44c9b89c137121a6e2a24dc4da9b888d37110a6e26c4cbc2699790532ed2a65ddd61c1acc38369832e62862a95f9b2cbf35417b0ff2f61f15ec412bd883177228a8629f2e30fa5c62953e206a7c4df4ec1d49d55b0b8c19a755e55cbc2ab9785966c232dd4555a399ab362a9611052bf3845609a6abcec44ee05a9508c51cfe8a39fd532d54265a8054b26c9b8d39371a68b0a32113ab02245454a52da9873b1620baa39fe9473fb09d03b139d82a5361d4a69028dfc851bf92a37f4546fe5265e084cbc7a99768932eeca6e24650c5469b89bd37112a65dd64dc4489b89b93e2292761864eab089b89ad3711026e21f4cbc2497cc2d280ec2480cd4889fc8f04511829f22069c450c068a18f11034ea2069e),
      (51, 0xc5aabd8e8f826eb3c62d558996aa532d40a6e3714dc6a29969f5371a79d0c6434be309b8d31371a5265ab14cb506c38254d2f90b25cf65fa140bd87bd7b103aee4502e3020d4280d375b134d9ef4dc7124f86a5a07bab1d12067ae92cd82359434932873362d8149bad84e887f3250fe329d62c73bf53756fb16aae4dd5bc99782532f1f265da34cbbb4a18a9537139265dd7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25206 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25207 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x283634e492adc9256141b0c28361abd87dd7722a2ee45572498ee49320a0d9e38d94b71b2a6e36509aecaca65b4d4dc32ce67d65c0c7b26e194724998506d01c63b2b8065b450c381a4125bea068690530c9584df503dbea09064a2f0d208a192b143482086905e6fa8181a419432560922135242af84884d890abe92216a1fa994459a848b35b370d9b22cdf04096d080b251166fd204b6a40592db6c3f9025bf1fa9781a70d034839869cd60d21b845a3f87105c0e12bf22d1fa38833c7096b069c320d20e2d998387105b8e12be204b60405918812d8901647204b7c3f53007105a8e12bc1c419a384b1c710598e12bb2442764855dc9109f1215792442de3f535034e1b06906f0d39b41a4325ae3c535c783),
      (96, 0x5f9b34bd87a434e0c2ee44f5dc8a45c61ed77229aee4561c41569d8389832d39025a54ec1ccfcc0c4812d32760e533dc344096e4b8c16bfb0301c4152566088cf7db0e20bf2e3062f9875871053b0e0c461c154fcbca9dd1cabed8666db0d65cbaf1dd1ca15aeba774716f98751f30eaa94d896bb2b0d7656932e42265c164dc2a69b848932e09a6e12152a622f6b32834e120ac87b7ad2ae1a725d370a5a6e11e4dc23a9d85fde56d492212a4ec2fc719ce0910aea65c904cb836f0abbddd1c9bb0d5f74a70aa54a09d737c869c2c158fb6eb9bdc34e4f2206a3440d48881a95c9257a65b4e4dc330e492d4a0d89a6e195724972506c5932da83924b874a70cc38261c9253b924a8724952db61d4a0d85b924c2),
      (61, 0x69c144cb90a99705d32e0a1221230d382e1a7215370a826e12024423f129d2a1b828922120894e90719d28910a8265c914cb838f0abc2216dfbb0d6074a7109970621f0f4b70d9a61c18ac382b5832ddb065a961c1564096a2157dbc37053855c3f0dc14a032299025a97db0d8db61de1570f19ee1f6db0f64096ee109c441edbf0d3838613580e7578069c912e5d8105bfb4b8c3bc0f05380c8a43882b4ad75fb6eec02b30d867bede032278e20c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25208 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 4, 0, 4, 0, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25209 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25210 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 4, 0, 4, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x97d1e93c6b7e49040cf1ae04fb37c5c5c3d86fcec8d74c9240fd235ca246b8fc8d71961c11b235d26771fa48d7149dbc8f38680132c8d4d49029b2eef35240532ce0a657709a94ab35296a6a52f4813438fa684322620644c38c86ad190d592048fa3e91ec59a0599d5052968164c4c34619138c32291864562cd024cea6794b3da3025a64c4a74c1f97983f31307e6660fcd4a59b62e2e1b2fa3ce5b713c9207a96dc512966d4acb86480e15901c28254d64605670c8623190c452048724090d89523c0e24752b1f0a563e04a5a089313411f48763e90d49207891aec1235d624903cc8d75f91aeaf2048623e90b8952198f9c2d1d23a22cd044687c08d0f851a1f0630bb74507b98a0f7516681a283db4507b7),
      (12, 0x9b324899648e6cbbda65a1461c102c3820248fd030df9f4caef6995de936c510c0ad0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25211 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 6, 7, 4, 0, 4, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4f9a189b8e7cd3337d6e04a4cb440f0abdeb06c8a7ccda4f99c09f33793e751498e92181a1d2634013e71427ce26a11cf43035213e7148c0ced4cb4a09b8cac6066d184b1b4dc655568e7ea6a3d265a51a834415526daa0d2855a32ba8343b568e82aa4dbd4d47b181a0f2633eea0d0e17178aa793174c4d5294691d28ce1a519c49f33b53e679a7ccf14f9c8a9f390e947164d4e2c9a99c3353388607148ac94f9a9a469f35213e6a3524e7aa49d0b471cdc607218c898b12a6a8303898564aa0c0cf11b136e1c51ec6066f184b1e9499f72934025267f87147a3140946999c06c4db514d913691ea862c6d0c58e218b1e140a73293a4a527488c0d0c9319fe842541084aa508e85181a8c84253e8004a4fc094),
      (12, 0x181c8a99687152bc50c0e281592a03033cd32d0ea6e3a01819c0612c713e683a7cd0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25212 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 6, 7, 4, 0, 4, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25213 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 7, 4, 0, 4, 0, 5, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25214 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 7, 4, 0, 4, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0xb6085b6c10c6d82195b0d4eb61aa36c354ae4933dc85dcb924d372177ae49355c85dfb3049d660942c041ed803f6b0107d600fdecc129580840b007f36b15bad62b85ac572b007d3600faac01f65ad120b5a2457142bac0418d80832b010696b74dad6e9c5c4c34b5bacd6f2f52d6eb3db043db608896c1116d8694db0d30b61a6299670ad6e955a4798b304cd6609c2cc13b590416b20831641064644c4d90d183691f6321abac621158cd1cb18847633476c621257818daf02b95e0586c04145803deb01053600f7ebc0b38c8621b007c15e0666ba0a4d7414bae829b5d0732ba0e7d741cdae83c75d05d2ba0bad74179af04455e07e2bc100574244)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25215 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 7, 4, 0, 4, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25216 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 4, 0, 5, 5, 4, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25217 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 5, 5, 4, 1] 8 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x2ea03add408b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25218 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25219 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 4, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25220 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 1, 4, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25221 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 1, 4, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25222 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 4, 0, 5, 5, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25223 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 1, 4, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25224 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 4, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25225 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 0, 5, 5, 4, 1] 5 18 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25226 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25227 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25228 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0xbd81d979003eec038dd8073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25229 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 5, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25230 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 5, 0, 5, 5, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0xbf02217e0446fa0025f4001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25231 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 5, 0, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (39, 0x18b107b1668de043d8c087b3810f5f12320604824c09047810e93021d2e043a2c08747810e87023e7e047d0c08f9b811f3b023e661418ec2831f8506430a0cd61419bc280918501270a021e14044c2808b8710530a0b1614163c282c98500f30a01ee14037c280718500e7063f36047ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25232 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 0, 5, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25233 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25234 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 2, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25235 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 2, 0, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25236 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 5, 0, 5, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25237 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25238 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25239 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 0, 5, 5, 4, 1] 5 21 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0xc705c38e0b9f1c1726382f0c705d98e0ba71c17d638300c705fb8c074b180eee301dbc603c98c078b180ef6301e3c604318c08a318112630244)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0630
