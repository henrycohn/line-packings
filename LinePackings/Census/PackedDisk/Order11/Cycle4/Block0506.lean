module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0506

private def images : List Nat := [
  0x49d15998349013742ab33069202ae84d6660d24051d09accc1a48003a1359983490148ba6b3306920004608d25410fad26e8accc1a480201424499033a8e9c2ab330692000240090730cb98082520cc8d26e0080821a0d92dc003a2b330692004893ea402e066008c7d5029acd0510024524d3be2c40804849477d566752601360822cce9d4026c10414986046a453d209b8c25d510694557180b991914828e30973441a5138803526d5a63101154309b24398201152444efacd948a4043bd4231002451526be22200cea326b4c44e300959b2295b448954c08a88e68952a9811491d000912611e7550c810092a2a2f69902012b2545ed599d5988116111433a6b009b0410c012a8c23e299818454dd538d303004a930957a620119d5821656ca48100957aa276c9020128f544eda45840266672c6051193a45233bcc201150449edaccceaac026c1041180474a095b68023291128ef9218022a4615608754ce5cc408b08811006621538be820119441a6b7418022a8613e48808c02328e8a57311006621548be423008c83a695d6020115243cedac0ce5d4409b0880090d99811511c0129b330229238020115043ced9c66a201f5121a7019cb9881161110335751026e22202436a6049447466c201353396371a155804d92091a30804ccce58c0022a4613da880804651c68a5737008a918556a20033a6b009b04104c30093a29f14898601234549e91308034a8b4c5e251006951898bc4a200d593131781c6122936957131002431527d220408ce941656d044019925452facccca44407a888300489308f8aa823008c8392bac84033a6a2262ca4102012b251ded4cd84046a253ce833ab31022c229c2442a604944641020125451deda99938880f5110e65269010f1508c20115043db2ac68e2013333563819d598809611519b8804d4cd58c4401988545f490806651047c950100cca20917aa4600910612af5484033a8a2452c930801228a79e3380912a980f511823008c43a6bac0460114e64533a804884cc07a88c1008a938d14b2823008aa31e98cc4401988551f28080664904ac14e100cc920957aa0dac1027c80451e325100fa890d3b8ccacc408a888019938880f5111301154309ed440ca20053a21af8c552abc043b502899d49804b6a08261006a4dcb4c6266526012dc82028c309f3415711308034a8b4be13746ad120ea2004a200d09312fac4cc954407a888,
  0x4508d28390da8910202af928ed01148149f569e20309d04126c551d584d6660d24008064118eac1739d5d15998349011aba6b33069200023110c9414fa0880428d06caae12200255cc32e60228c29468c4bc4e800d24308aa4db0aacce1a4801290024a0e336a683802ab1444cc0c208ca9410fa520f548ec01123018446229153e5193d543b00448d42410128d187780482020f928edac5d3599834900ea426b330692023474d6660d240022e9accc1a4809d1d1599834901493a2b33069202547456660d240026e8accc1a480]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20240 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 3, 5, 5, 3, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20241 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 5, 5, 3, 1, 0, 0, 2, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20242 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 5, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20243 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 5, 5, 3, 1, 0, 0, 2, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20244 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20245 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0xa5a040f9d80029500c2d16020a21010518814231c0414480008e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20246 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x5858984c834416162013223909962a84cb164201a940b0afb078650050fc0c1615f40b0b0f0991e284ce88826744a100d4605857c83c32881836700b0a41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20247 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20248 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20249 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20250 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x96505c180bda2b957c12ca0b498b1ea18117b211d0795cabe85e5e1a553f0a1e416512c9f7430178652606d2593ee13163c830226e5240f7293050940d404906b6a50350d21178813e061c6262d44b28242593f6131637098b1ba4b2737241b0e060455830226c1811352305b1908ab8c88cb8031315b2117891020ae46262da2f2f011795680f978607905963a12481c05700d8430c6262ec3527fb192c6b8c4c5945e5e002f2eff16acac8ac45e45204d8270d9b1285820707e603017b21c1fa70d90748883e144014a61e0edc0d905b06c81cc3641801b20b50e117886c81c436417c1b20720d905f86c82d03022aa16003c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20251 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20252 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20253 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0xb0161c6625c52c05791985b08c81aa6640db13106ce1602bc4b0125e4b281b2c05860bcbbe05e5598580b0d3013af17cb0c45e55965d1b0d2d058112ca068b0161658092d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20254 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0xd6140c6b0a0e3589089ac4848d62426580ba12c04a21a42df8d21700580942)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20255 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20256 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (88, 0x3da57da206e10e8bccc7b4afa3c301f220778ca481e452609e3a2f341e1810ce8ca02745e693a2f339d179ace8bcd48a309e37257f9e180fcdc7b7e786044440ef12207784e8cbb67465dc3a32801d194086c2a867458293a2c159f805950e098e3610ac3a2d268c96238e8b4987204134282ab89c33f50405241b2d970f076b06ca43c36522c1b290e40962006ca45036522a1b290d3f00b21f80530f64a3c7c1f02292c2a9ec9474f0c0a8771cbf291c5c149615ce8bd087860563a32899d17a0ce8bd0a6e25233c302a9b892b8f0c0ae771cbe3b8e5e1d19780e8cbc27465123a328a0d827e8e8b4bc3257c53a2d2e9c808ace22da86e251c0f04cb86ca44c3652321b291237129086ca4603652226d0157)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20257 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 5 27 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3b8e5daa8c53954629ea833f95419fc2a8c5d95462eaa834063892eb06ca55c3652ac1b29554d1023299699d247baea4322b5114b01dc729142371aa11b8c4d13f0a206e20ae52629a27df1e34b32207828ae7332572933491756a7d4ff078d3c47b4b02440dc394981acf696023c696c440f0094903cca4c13e40690f1e34b6a719488ae5d3240690b2034862689f68dc960c3c69681e34b51b8f71078d2d6881e04440f0022077fd3035fc573dea2232f691197acae5d364069ca2034e5a48baad247be23c69f91e34f1a58599070159a3610ae4aad2f0d49f4064b1b24068d0491757a48baa478d1c28d1d1439020a89c36012234b81c1fb00d913323855804014a41e0ed70d911306c87bc3644541b22250e119306c87b43644501b21ee0d911486c88911a3a247e0168),
      (50, 0x1344fc8981b01491759a48f7cd245d625d2b8e4d13f12606c00ae5b7c9a27d43c3023a2077953035d6573c172b96e1248ba95247bda78669c3c32cd0d49c55245d42785b1446a1c48d4e4346a4e249a27d20d94a9220779166aa389a21d63c302c9dc72f56a349ab355b159aa8fa488aad623d767866a33c32d0abd517924454e785b17532d312b49dd83652a89a21d30d94a99dc72e9546278a833fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20258 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20259 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20260 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (73, 0xb61b106614762d86c3d829634143f015fab34328c5c56c361cb619e05b0d84b3924d0287df00c3f4a5e9a862d86c216c33b4b61b2360a596ad86cd19851d6b61b335b0d903052c5d82961c923eb90a1f80305276d7eaccabf565c5d2036328c56590b34ec72ae55b0d912d86cc96c363eb619eb5b0cf2ad867916c3624c338ac61a018b0d00d186806ab61b115b0cf1b0ce90d88735cb619e25b0dbab052c318293a0bf567761b00dad86dd16c33f6b61b555b0db23052c55829626143efa0a1f7cafd5a197ead04bd350b5e9a84ad86d516c36c6b619f35b0cfbae8b4e97055fab619fa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20261 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20262 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20263 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (24, 0xa1f822d86a7db86a14db1a8e5b0d4b04c9330267df6133f045e9a852d86a556c33641424cc6c8d25b4c6a59ae1542d319b26b84858002a85a83496d31a95698d4fb406a3800154000090b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20264 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20265 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20266 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 3, 1, 0, 0, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20267 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20268 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 5, 5, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xe232e6711972388ca01c24d5cdf2946)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20269 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 5, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20270 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 5, 3, 1, 0, 0, 2, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20271 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 5, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20272 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 1, 0, 0, 2, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20273 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20274 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20275 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20276 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20277 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0x8710b04388585e8429d0e215f7a10a6bd0853e0c427f06214082109c3b0893dd844a10c223d8510a8c28854210038f0621428310a0c1084de0442730001c47f00e13f08955f844a8fc22517d11203e88909f44482f8223a7c111e3e088edf0447cf601e477097fbd08549e61cc4f02143724898bb84bddd844a4ec22537580103a456f1cc01e0e49130)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20278 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20279 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (58, 0x276146b380c309b895b4e030766e25712c21569610aa4b0855e5842ab2c215378109d3c084ede04279341e3199111fcb0857a4e12fb2c21589610accc03c0a5c4288f0213e78109ec00070e5842b92c215a9610aecb0856e5614bd2815ba891dbb46120e6309075123b718a2430448ee024091171f38819384d2c48eda23a491f1848368c241c46120de48152f18483b910baec48ed8220009f20488a8f9c61c74923a3654551848358b16adc51217e2476ef100052)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0506
