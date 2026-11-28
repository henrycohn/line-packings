module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0006

private def images : List Nat := [
  0x820d2a804a7b080140069208a7b404139883417594242750065a58420186151d05a66403046a290f8cc0050088119af88002740065a584741869100255535730d02004a9a68e61a0400953481cc3408012a690104a622913be4010248341a55b80050904019d16284c0128833e338c92f3b28a100803104a7410dacc805324811a157a67158dd569804301c24308a8cea2020ce51191ac98aa0088119f19804481948935f49c52f3b28a100840384a8190dacc806094e322159a85401248335f15098891006851c814806a288c8bc480514693cad846a979d9250804010cc709538d10020a8a332299b8041314674d358100c3394244ab1a45e91b26b3008022848a30ce9c50254244019d464048754803324a0094881006749801188c8214facd020524453cf164840ac08869dea30090728486d6601208a719919d6717a46caacc0246af48d93598040090034944645e201208619cb9d0c013a0a23133a0806521c46467501182351487c66010248229e78b00204a04434ef530141194443e3300182328887c66022848638d0ace514bceca284021a1200aae2256d2018a91848851c244806a288c8bc067118812a558468f48d9359804601c45184895608141523008eab6027224601195580d200a0e2256d00a0a4180474da0121503008e9b400611461221370900a488a79e2c8cde91b2ab3008402a0e11a4da21d0a80923090d5a840a30c8895f20184e222155b644029cc11a159204a05104644f37468979d92508048cd2f3b28a1008023846629119d48072986122558015201102335f10452f3b24a1008020a8c42a277c804131c854cf1a022f48d9359804000024100663d4fac1a75490201255734ea8204023eb369d504080400082331487c66011888731519d60fab4ea920402564e69d50408045100c92046855e61018e41152ac26fab4ea820402100a1228c33a71ac1ed3aa481008a2024c30910ab8040298612213701f269d504080401046a3a6b6c10021854945697b04820250abced508067308a8d648308049220d5d5c2300946452b9b84401a8a93db04008aa098674d31122550288c89df251010a3ce34b20e64cc01228a2008ca094893cf1a2880932271a5c40090c33a755c00455052441a77c848a020672cad138c0a426b2b51401142619d34c4156126e48d7034002410cca4d6e32040a424d2adc640812855a55b84c3028e9a4ab8098604a914956e,
  0x8083394464ab08c98f3aa8810094831e7549020123563cea920402564f61e0a200489558f3aa0810080831e754902010403220c22a5470048229c664eb00498f3aa0810090a31e754902012927b0f0510024564c79d5040804045ec3c9440090093d8782880122347b0f2510024468c79d5240804ac5ec3c94400900031e754102012ae934ea82040200823390a64ab000004518487458a202123090ea318402a46122147008c50a9279d31408068118e9d142821d5200cc9284603984442b2549f469d504080483e8d3aa481008f8d1a754902012af934ea8204023ab269d50408041180c9110ea4140201503090e9305252204019d46553179d925080430814711934c54a65004408cf8cc4604904551f1608c0838889368a030867284895622301d42220d9285042a46011d568880928c8836aea262f3b24a1008244804ac0cb6be498bceca2840239868540244944a30ce980488288694002ab8895b452400d4511917a1c69400255184142403510453da871a1500952611c81560032e6c201c62310254ab072053a80cb8b080619d300910510403495043cada8806921d0695758a66f3b28a100820190a849e56d60813aa032e6c20102740065cd840008a139913a66201250521a77d0c203a0465533508c04408a93e8c8be891b26b3008eab0d02004a9a44402146849b57026c3388012a29008cc23a914ae622020833aab9b1f28b4eaa20402566f69d5040804a41ed3aa4810092abda754102012157b4ea920402020f69d52408047d62d3aa4810093abda7541020100f8b4ea920402026f69d5040804851ed3aa481008fa45a754902012b27b4ea820402024f69d50408040104c321548be557c5a7549020100412906652337000f69d504080440a40256065b5ee81a550090d5108090914619717d62f48d935980401282349486be2ea1a130090d5100e34260121aa241c2ac8065a584]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g240 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] 5 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x11408007aebf03d75fc1856c20b63b304958a818b520085634042b1b0214478042afc06213a03109f0188520042ae8021578010abd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g241 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g242 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x40583c1d27900e93c88749e483a4f281d27950e93cb0749e283a4f161d278c10161b04c4364323a3419438e0ba57a87873283a4f761d27bc0e93de8749f243a4f941b253109891a04c4430323a46173db80a99d784c494826246613110b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g243 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x85042010ac4140d64098a4004a1716220b98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g244 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] 7 22 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0xbc2e305814f42a0ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g245 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 0, 0, 0, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g246 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g247 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g248 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g249 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g250 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g251 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g252 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g253 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g254 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g255 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g256 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g257 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g258 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g259 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g260 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g261 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g262 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g263 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g264 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g265 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g266 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g267 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0x3814e41b0fd08d03a0c640128300190)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g268 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x983f444c1fa3260fd21287c88903f2c421f9d2380759142f80843f3e421fa0200f908fc4cc47e26243f132d1d0fca0f02cc4743f2a361f9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g269 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x4e910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g270 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g271 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5f319c2dc97ad7a59a0bb4dbb5cad20adc9981686386a125de53b8c6a84977d64b074971c873792fd2c0259d5c0ad451024f4ba660a697d752e854297320d2f40de2b0bb6d424bceab67f35489b0a9d7cf94a5080a326f05092f32781aad3c0dfe5607e6288128a70be4134e3406a800e4ca5c697a064d2ec3ca9506632c83731581fa92601b051025f488a19a3c0399189fb6860e6b4092f0a2a0569024bc67d494844c04aa1146e4b486747d49492f40de97540b90c53fc5e81674092f720497b508d9008259034092f61f5a394fad38e7d69083f0a7b9f5a4e4f62e6a7907c23b83451581fc0ea0cf072008e388f649bc99e4a204a06a7eaa36bc469aa0034d0f96a65625333b8bc1958964c6f3da60816b2f40ca175e22cb4c4b45906e72b03f59505630a43dda51025e),
      (44, 0x64b6e3b25b6adc2f8dade816d6f40d5371c458de4dda6f2678591c3bac8e23db65c7c6f25f938a34db11b41588db3ed982bd6040b5302069daeb5a4d759766a14269bc9bbcde4cf45432d969be0e344bf0ce28de4638a206740e4331c17194b576ca5ad637937ea5c52e992db08c66f896337c6319be156e4bc4bb4db26236f5b09de0981034ac081a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g272 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x43c64607027f238148b869065c2826e07063910925dd8386dd25c532d92dc0500264464b6f79bc9bba0a40c8f542b57a990d40c06c5ff02fb0026457fc0be2781ac5f8023a6f26f12881293ed975df04deaf662987ab0fabce4649464dfcf0913c7319da2ed15cddeaf48e9054876ab7cbad5b9dd20abae6165428812eaf448d1c802f6e2915f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g273 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x991071cc883906c3fa53220e51b0fe98d87f524c41ad2620d7980fdcc98834a5c3fbadb12fd960fe0cb07f02543f9f2a1fd09400cbc9883564c41a7241fb7920fdc48806e64003251e1fdc43073ac787f7a3841b51c20db8e106cc687f0e343f891a1fc58d0fe146006522c2b9e3814c51b0fe8a5c53122841a910912f88489644244ba2624d910912d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g274 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g275 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xc50fdfe4c3c432616578a1fbac80fe36387f596828bb8e1fd8c70fea91446631841b18a1fbdc50fde5540634600326451b31c40f9de1c296b0800634e8164c12bfdcfc97928460b7626eb5a740d95057a5b0102ab3f25efbf144ddf5f076f6b2bd42305ca740e2d3a06c6f22339415fc2bbad1edd42c8e7e4cc74e81c4b9b45fdc16a829d03876e8156b4902e5a4816ad240bb6d18fab48fc8576053eb44b216a81579f92f2d589532d2414369209bb4904eda4827ed24145671f65b2bf6a5589552c4de27618154af0c9b5689676bb028f5a259bac2cd7cfc97c2ac4aab5501a9a51355549c4d2944d51501d86a740bcd31da7e944d594a2613a4012d51c1d428a27733f26649f93314fc99968481933d55f39eaaf9504fe067e4cc33d57079d201c4e4146a6e351b341239),
      (14, 0x338146d9a1a41b39010d9c7da732b31d4a2578cb178ae387f5f1c3fb58e1fd9c70fede50260b143f778a1fbe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g276 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (4, 0xd10f9e36c4bcb401ea79e911a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g277 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g278 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x38c90b3c6485ae224092c8e269b65c74db2e3be12425f09213390506dc2484a4b8a5b71921638c90afc448176d89727092127849091c14808df2406ad0c7b3689023bc048cd42426a5cc81b765d95b9287ad78247ed812291e01cbb4481643073621839e3689031ab4850d5a427ead2138b486768629ffd9a406218a82b60901daf0490d782476b4122ce4011fab4852d4242969d212b4922d6e29160)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g279 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0006
