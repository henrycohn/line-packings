module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0467

private def images : List Nat := [
  0x5468c2026233929651c404c4682e82200ce54d2c8815261011119c98184022a547a1b4308045424f436423008c8552e5c8c2011548bd0d4c68c2026233974100ce8aa69232698b080a88ce5c0c012a8e9b089a4902011ec544f46100243e1251e2fa2880988cc48a0401988a494f10248a34c55c1c011154899336380c11a1524de85004e342a44cd8a8be6920286129b57c524048c2535f19a480a184a6804a452243cd8e03e2920246129a0119d5991316280244aaf21e2a641c0232869a848010468554d7a2468004aaba6923229a3080988ce5813261011119cb7c68a202623312fac944044466241092880788cc4c9f45101111989abe4a20222331207c94404446624d02004863e4aa0a04019ca9a594a098401a6e5a620888cea926d4298271006ac1699a84c200d5839339b21471960120b0138c024d4c4d5f2ac102680cb2c8440198aa452f819020124c53ea281006729336515144aaf115a602a20232829b8c8999020120c53ea0988cea91b0428111199424dc8531d45101230911718801219092a824100672a71650ce2004a652299c910abda22acc09a68c20226129e67080462292540483008c7522b9a250abda22acc0249947c409598501180463a695d55444a2f115a60009074ea65b502229cc9d409818514d184048c253c0412a7533da88298023a829c0c8531149c445798005008c90a2e3228f9b080888cb4d5f361011119697184022a146a2517d58404c465a40f9b080888cb4b234510123090f1208033951a324271006622925401211994245c854a2aa204c3008ea324a20206121f165144048c243c483008c7466ba8192510103090fa3e4a20206121a4532919812e309f1a288091848681f2510103090d7d64a20206121a0008ce991b04294465233025c6155f2510103090d9c5d559982011348ba6b3304022448200cc7524a80088119caa4db0010c243954932138ba8c32c0241402200cc44a0a70002332448b90a8898601288549ee130c02510a944485100683992a99c40090c84954928046505171902438c02414ca4cce4080483152aaa40232828b8c854910abc4569800708d0a91b242912742ad115660220ea4da22acc093eb0409a032cb25518404446726af9c102680cb2818233a849c10a709860128a4c6715518404c46725c64080483152a89060114e9459433040229d492202800cea226c228064080473150989cc3009442a51,
  0x162a38c09a08c8c41571853221ab88a8c30248229ee151860490454682930c08208a7b014718532220b88a6b30288231eb051c614c888341311a15235e85481461851221cb8828c30a644397413080345cb9a582710069c1754ae4eac0cc100895098401a707552c551c404c4682686200486424a782ae84d2419d8a8aab2409e0334b21100672a14626a2718049a99149a040090c93d54819020124c551f0138c02554c9a6a640804831527c8ca100946262f03846854936a15164d24050c253e2661002a21527ba60232868a848544047545369910955c813406596b09b902680cb2be54510111198904dd48a4833b149951840444672e50a2880788cc48906011d09d56d34002449d4511903004893a8a232a6009107494464846011d0aa56d4c6ae202623356030912a91f153229ab880988cd5c0c01228e9a88c1208033214929e02204682a936bc48200ce54e8c88904019caacd91120c023213ab96670804542924344801a1454dc4632840090f84947]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x21cb6010f3f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x28988842b3362159970f345e02898941e4016215991079026079a2f4144c300f1f870e8acb828989c344b2e1a25980c12a705cd6042869ce1334e90a1a7404cd3a8144b30110f7a061b4503c811c186d240a261d048594818a2d4083514020234)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0xa8321c5257802539811495dd8a4af042e6a2027599013acc609567c8445e62222b28)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0xbc24fc5a18482d0c2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (67, 0x185218cbc709e61486230a430978dfe09e3fb24f1fda218a2e93c7f589e3fae4f1fd5278fec15d2048aa90b45854262ba40a97026dc221cf05b0a320310f095d20589a63d85854252ba40995d205cae90285748182ba40884439b0aa90ac5548572aa42c1552164a62d500621e2088d211441230823fa44b20e408873a93c7f70823f9e411fd1278fee93c7f78823fa04d14c5259071924065c8e3f44471f9f238fd091c7e788e3f40450094218a721047e747e4a003f24ff1e927f04439d07411b8390c721b050f0d07e08640014310031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x22d52bd1870b88b54ad0b9acd05cd66d1031f406205c43c0b214c964109029e06205a10abfd9d6055c0c3f2006205d3512f220c9530d44bca75816d2689fc9e9b610f4db567a6def400c8c1fc26e0f4db8e7d26443d37011e5c458eb0354774fdb2698e1934c720e2df0a75815a3938c684439ac9a2916716f8c38b7c49b9f1b4da0ad46426783512f09a09778d04bba6a25e23512f19a0977ccc41966426ed321377188093cb8127e111a41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (34, 0x14a795ca3354d500fc3a6597b932cbc89a6d734f1b5e27188b934daee9965f24cb2ef9c5b5cd2c69e21d14ae4a8903a4c2e3c2e6b121434f0099a789703d7c221b42930b86061b55830daf122a1d6553cab2a9e5723cd534aa79581d14ad1a0fc30d07e20683f0e110d98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 5 27 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x5997348a4acf4445e66b05bf7542235aa111b1549206aa49045713222b4334554920aa8639b4e3117aa111b52a240c930b8e53105c29882e94c41765c0f61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (52, 0x6baa6cb5d53698e7b14d754d66f2793b5d5361aea9aedd28b4612c21b09609daaa8ccd3552a6d897635d5219aaa8c6d554656c279235d521daaa8c8d3552968a79ab3c144d985a0acb32c8612bdf3095fad9104b0c556e5612be6b095f4184aff0c257f7612be7b095fd984af9cc257d1612bfcb2209c98e959ec556e6020cd33096019800acac0056a5f04e3af025697812b6ba00015c04b6ae025b96c12ccb4001b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x5c06ddae036f2024d3f01269d5b06d32e03791fc38b2fe1c675c06e5bf871b5701bcafc6a8510ac45bf1a849f8d48cfc6ad710ac3ebf1b491f8d964fc6ccf7d1e570305ed4282f421417a4098bd385c5eec282f441317a50a0bd184c5e98262f48110f33060c4203062ac1831220c18970a0bcb8505e60282f22f80116772fd63d904f5dcbb3cee5e73772f393d904f9e8733cee650979a235bb9942184b0fe758343612c4c309626dd4b18cc2589a612c4cb096270221e6ef0472038b8401c5c1dceb0684c005797107f4ae0348d6c1a20b60d0f5c06922e034956c1a22e213757109bbb884dd96800e0ee5e8777328b3b120d184b13ac2589e752c638442691d2ff32b80d975b06c7ad83639c42766e526a9729355398d07dca4d4cb60da57109dcb80396c2234b81116c1),
      (21, 0x10863d684227b08562ac2e2fc21717e2821ce9410f9a184b4a907404d612d29c10f99442b146c259a25c06b2ae03599701aceb80d695c06b440943b184b4c2c259aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (31, 0x4290c78c295e50a438f2793da13c9ed49e4f5e4f27b12793d913c9ec09e4f664f27c22793e1c049a80824f524b2e290887a593c9ef8824f4c4127a82793df93c9f00824f4e4b2e282597139240a0c9e4f824127ac2093d692cb8b8824f5ce526a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x772f3a3b9706ddcc8c6ee65df5c0693ae03499c426bc4b29e72594f4c8828a8e2d96524587d060e214a037324cd17b2459912aa51212ca7a0221af7220a3d841dd305c616e3e4a711f2509893469485234a24d1a71f250810abea449a314d42dce6a16e4350b729a85ba0d42dcd1669408e9295c59a3ae2cd2271669148e929646c93fe2cd39d1949048b34e7c49a2a8eb03c51268b1893459c5596de24d1611268b289345a044395e224a84716f6438b7ae9d60784da0aca64175a350b709a05b78d02dba6a16e2350b719a05b7cc82f06641782320bc2188042422346f0a3b68851dbb13c85609e42b24f21532790aa93c85589e42a84f21572090a812c8944221cc44f215f2090a6904853c9e42c04f21612090a712c894096449e4901c70b8f7d43830821a255831002f),
      (31, 0x5c5ff1dcbb32b80d6a38b69228c60994040989964707e350bbf1a939f8d5b89964734cb231bf1b4a5f8dae61717bd0a0bd604c5eb5c025c0110d8c4985b783062fc1831a8554a222aa5129552898aa94472d16bb958b49cac5a50221b16ee5d9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x282626a995a224cad0e03186ba7c676c995a2b4cad164f58f5818c388995a534cad2a265689d32b4513a2bc09c2a57cdc4abc18b0b72f68cc9aaa974bda34e5ed1a533814f9840b22b431f95a18f72f68cb062c2c954ba5532b4dc552e94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xa628b31c5b33c18846299650906210ad2c98626aab6b2f69cea436e3ab433141871789150ea2a9e56954f2a83a28f89512242e07b004435fa8ea2d40c425106212f03109867a89ec0c427ba21cc0cf4ee8e7a774d43385c9b8958030e2f8aa7b6e1d1571)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x160b7f1412c6b4cb28426593c25ed38d2f69cfa437012b4331a5ed3889c623059950ea6594692a244a5c0f624cad0da6568a69c809b4e405aa92468549234aa84b20ad0c7ca9246a5455e2a9c80ca950faf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 6, 3, 1, 0, 1] 7 78 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 6, 3, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 6, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 6, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 6, 6, 3, 1, 0, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 6, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x16b19a6b406555942fe6ce12056308bcb2860758c231eb82d83600d30ae0d2e5582c12be2d315c1a37ae0d20d6c4bd2b01437560a3f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0467
