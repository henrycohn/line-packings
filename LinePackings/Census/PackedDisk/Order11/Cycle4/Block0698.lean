module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0698

private def images : List Nat := [
  0xa99c014d9041154010c29b948835c0218558291268194228c28bd12819c202e4c2228e010c29d148835068080d9388aa46677554c1a48071a001559241154338405c18444a468080d4388aa00462228c8494f100ca2490e6523489dd35306920006700536410450048301b0511d3100c82560c549e201106ac98e82c4032895939914c848301b0511d5742a69100d40940128c8ac1927940021853729106880471a74532291222aa00879b1c293d14010f1531c241813a288c89a0d954022bd0a3004e24a0a6552201944449cca4502518128308ea80c27408c44aab3426ea080961140229cc1193584802438c462e149b8cc102b051112a198204dca22210120c0ab94464d44031d3a9a091c0ce1024861154aa46c9c1c7510006508a309f2440091b27071d4400152011028b0ce1cd30ab1c559812011027a9868541383ea4521a71c848201ea819945008813e4c342b212080a29c6645eaa008814d8683c482028a81993a89040494e33222aae13018a97328404d4f899891b880a313312a27a008813e4c3416a6500440a6e341cca809034d42428482022c919d5a090403d503326a120807d20664c024100f540cc9820e11a8a64905500881468e349af202aa8cccc48d4241012a38cc8b8d0202ac409530308ea08c99c16a01102a49c68364aa00881458672880ab2333392354aa022051619c0931d411931595c0240d5928486c80440ab0619cb54aa24100d819ca04a153098f4140e20950332889300f9d4464c5651480a23d066522c045d411933596635c2a9715a6028128d48c43ce31480e3220465572041f52290d38c80539959a2271900a6527143ce3a46424100d599d454848201b03395160088155c69100a9d1cc444e348d72aba05698040299474d1138d51a090403646751ea011029b0d081aae9880b4918a908807d106645121180d8288ea890a650c09b89030212a890b6bcaa650482022f34a92500881458671a00409b522a4fa3233480871adc603a145099241404138d3622155d1937240438d7010148940cca3ca0209868d10e9ac022199382a8e4c0cd954022bd0a12010336447556e8300491aaa121027caa0315b0598107508c4496375580240d35090603a14121736960ea9a440350251a00409b222a8f532824100f91a00209c6651109ad546008814dc680808ac0ce549a520151a4d8879c620221271954694480288f9199488082521f43424d,
  0x248465222c75048a9010538cc9009240950619d5a89c03209162a40138064122c54a02700c824d8aa3c522010a81994012461299043a8f88e934b0ab3000281008538cc9101212186829d491011a29e66246c202757c4cb48c045184c74910a99d41017061112011461459243aa6650409b94444048918107288ca8804820ce54aad61013a2a267246a202747c4cc48c489100f540cca09102024a71994a99c202e0c222434ae55740ad3000a23e938a1a7198026126e42a913004c24688549e2301106d08e92c06131d3aa20b280c27419544965018557326882cb4010c28b14874c1583e64521a71b00430a6e522155100e832a69246b48dd5940ec20284031ca99a091b448302b0511d398086155ca441b355048201ed34004539959a2271cccc102ae51110a890604dca23235338408218454a2aa090403646734d2101e881154100ca24a8c4c5eb33840ac184448535d2203152e602b372c46495b03424ea880b49194338029b20822840240c8931d558a15448c07a88c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (84, 0x24a96691d4b908aa3ec4b4f8f20987b81ced30a6a4fa5138bf271d33041ca981d0c6a106dec073762130d970969fb841325924a96591d4b8c8aa3ea4247022099dc8c1c7687cfede3c8ecd0fa61c041cae438d0b6028edc1dc7bf0f23b302cc6203b8f7d1cc7298598c4c6f1cfe0c4b270838e584dfc3020e56e1380a70836ff0d1eea0187c160b4cfb1994f58c1c76c5f02f62d55b9151ffa041caf40871a6298b0413432d890a19820e398232e5510a47088523883515e81f4c33083952871a1a83516041a8b140c47490598cdc311d261581a50b319c05606a018963c1071c009c283041ca902710f0106deb073bc1030f814169b640825eb038def011618c045e78012eed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 1] 8 62 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x191f618c4cda4611f242e8fd5178c9b4ba3f3e5948482ca4259652124b690a25948472b91069547e68aa3f36551fa3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 4, 2, 0, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x1283728842f78453193a18c119109e3c884f0e3994d91c134212458b2862f4c48b0d8a3cc15d1a993a842fdc4217e42298c91109e68863043421835a080c1502af407f4f363e19e69f0cf30f4510079603d3b92369d52eacea9782732bb23826839bcaa58de54d8663f773691739a97d90d25120663f28)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x26cc29d36625e9c28fe4d9896a60bf692c50d6692828)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 5, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 4, 2, 0, 4, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (9, 0xa71b925017cea80bcc13e5f94a52ee4368fcaa8c7e59405e629f2fdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 2, 0, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 2, 0, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3994ca9cca78d5ca110ae50897c09f22a813b9520536f44b997b0dc13998e35e89730f27159778ee8b99149dccc852d94f3e753b1a3c62a20e08938ae506c38224ebbc76c9de3b62ec1ac94531d22298e89b29b48ea7633753b193a45529cccda8e58a4f7180b03841345bc2266dd5a456d2c811c18ed9b29e7ad77e6f6a37c33481119a21f4270374e381ba62c942959e8c1a7037543995b233459cd92937ecb283964a4e02e046a96c165e8a633a63c2cd2d4bea4ee48e8b05ffd61c20eb1174116a5f4ec384b1602b089ccad8ce08914be4a395c08d22f50490e08916ae506a5ea6049c11264e0892cae506b5d1e02ae0468d6c165c7063a23691732c17fe8ccbf5a665e755a997dac9e03960c5a0b067ad331fcd9ccad84e6598aae5082572841ab043c55409daa902b4),
      (58, 0x98bc78732aa7883d85c38825164a14c732b5b860be69c111e95ca0e4ae50735728349ccad68e65982ae50743994c94285e3d2837270919e3833f483d12e55e4e1f8ef1dcf828d552298c518f0b32d94f436ca6d5ba9d8e9e3150ec45bd66ca7a135dfc61d4e89c7329973822462b941b5de3b98704488382246ab941b95ca0e270449a38224bab941be0682e3011832778eda3fc6c6514c746fc3fb5753b1c9c18eb0e0c754fa4718593c07ba9d135d4e6268d4ca1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (56, 0x8933d4a6ccac224cf5a9b3303883d873e94fc638e6269b309c4d9866471cc41366188ea744b4d984bac18afd6a59869b311d8933d426ccaa964a80d24543c4d989026cc6e64ca8769b32ae592a02a6cc26d64a80f24543b4d988e26cc6d644a0d29b31fe860db9c852eda3c80551c731175398826cc31536618eea744c8db7d4a6cc261366135180bdc8b9420ac18afa2e54bd145e3c5833d4a6cc47d3663f89b31b88933d52c19ea13665569b32ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x11c73124d98634ec4e167627233e1b80538dc9cf5ce827627069b30998933d5a6ccab27627093b13899809c2cb835cdde3b82ec1aca760d65ce4ff7e50976d283fde753b1acdca0f2505f5d3571b699089bcc04e125c1adaff1b2b961420ad82cc4da3f29180be0958fca3b06b3e507fc7282fb1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 2, 0, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 5, 2, 0, 4, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (41, 0x154175baa0bae5505d76881fbb440fe8a207f8510270288138d4617aea30bd8d185ed2881fb9440fe7aa133cd5099ea9c4085501ab3a925a2d18d60a8c6b086f29dfa80d67538a326a035994e28b1a60599d2ca31e96574946357ca41313510402e8c2f614617b6a207f7508c6ccde530d4232f0a11954500b2f4de569e6f2cb5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 4, 2, 0, 4, 2, 1] 9 46 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2ac11e95608f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 4, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 4, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 4, 2, 0, 4, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 2, 0, 4, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 4, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 4, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 4, 4, 2, 0, 4, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 4, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 2, 0, 4, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 5, 4, 2, 0, 4, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 4, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x1580ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 5, 4, 2, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x16d0a7db507b35a43b6ad21eb3620bdbb305b5d882f76c80085620be5b00a855782cc6ba3e435a0094)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0698
