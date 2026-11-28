module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1496

private def images : List Nat := [
  0xb30937015581848040ce20a5662914b40d59b8034b08a009043425663aabab12e85c60349652598a03a6811a15231ca042a811a5704086131d442ad3008ca2425663aa9019c2252d2532290118235a9043a6b232ce02a9030912b09005524e2322783ac034aaa121a50284c21915742578100eb184bac90d710168184bac90d50082b31d2452271180853091a59d3bb93092c60351a501a0223ad45326981a40756ea2312350082a5990449e7308128388bad989118168208dac94f3004e8490cb5565100c8855ca95da5100ca44a0cb51e5100c8941caa5da50118233ad2442ab11008940cda59cb700868558895d63118109208dbd14f308089408da59cb118124288fa5991000868398895563010d0730499d95401048a28cf959916008e50a17a20d20008c509d5920d003090129d232297040c223a56532a901046731158595300804628d375111301d0112d242994101103125673154120069508d8594f102163111373154612d4501d2408d012004a48cf55a0d0118a13ad241a151008c519d7922152398a042a811a57300488115793995011c6132d242a910091221a14531d61008a41997941d5000d0111d24299401194501d2408d0100c851217a31d3b4d2c7546034165100d0411d7929940008e3099582152232ca03a6811a1510216410cf9299410212410cfa29960184a2411563a57612d37015581848711958015791848b11937015581848019d620a1462912101544188d941d601a0e20a5662914000d0710499b154011937015581848800d271049ab1566d1e5bc9035c0c050804b20d16524f9d923ab9855c0c0008d02291373297128064588f9519100048510d1a31d3010ce60a17a291210206222d462a4f000c223a14532691020821ad4531d3000ce20a14629122018a13ad241a15010d0131d242a97010483315583ad32019670955819120088e32995822570088c519d7922157118a042a811a57612ca03a6811a15102062225662a8f200483315583ad3011d6608d1a29123004a2411563a57100ce2221462a575080643091a59d3b4e27ab1434b88001848811579399512804620d375a91201c6132d242a910104a61913b3a150118a03a6811a1530212111d44299600944322967424d612ce02a90309120118e02a90309120088c32155742571014c21915742571014831197941d5010466291375a91000483115583993010465511165a4f010c263a1455a690080653091451d301048638d355a150008e129903225512804b20d16524f01048530d1a59d30088a41997941d50004622913732910008c119d25221520048530d1a59d3200466291375a91,
  0x1193ab8c35de0812a97920056c0ce008d7ab88b4cd91011d78184b6c914a4d8012af0321e501a16710499b15404082458d353e8d04d8012a90321e52018eac0c35de4850ad4920056c0ce128087c6d46966781af59b8034b08a0104eab150ba6670104cacd4eba627101469408da5dc9201909184bbd10f008868491772e8d2018e8184bbc914011cc50a17a20d2ad9c03426a121a55a5d095c60351a523275701578184810094920cfbb60b01a5071049ab1562326a03aa811a17011d0309979215412980452d0349e5925d0a2c60359a5011d012992322971224055a8e2322701a4223a16532a9011cc11a1452257100cab3091a4dc9011c25599245227008c4559136468f859c034aaa121a510088a48cfb360b0080a9c50ca9de50104e62ad0aa667aba77818056a04ab3a75818056a04a0090622a93732d14d583bc1c55c8c02004c740c95de5410088940cd5ddd5b41d5918056a04a92057ac0055b8cc2326e02ad0309144cec3ab9855c0c0508117a0d32b69601182341d444aeb2004a638d34d617bc0d59b8034b08a0118683aa895d6301186855c895d63710159b1433c6c8610138d9433be88ac1d7918056a04a9180d7d04b2c516011c2532d24522701186941c8a5d632004cab8d34de0b3004eac24c4dd65100caa490c8dde523276501d4408d00119030a969214fa326012af0321e553260152f0321e594160352ec121e5100cab224c8d1e5b326012a90321e52004cad94e4ce273004e9c2ec4d56592057a28078b08e12240552ee2322701182552d0449e771016628478d11261016a28477c910b118a03a6811a15259937015581848020528188bab99670082342cd44aab03094b184b9b910030967184bac1121180e849056de8a30808941c55d6cc1180eac1056de4a859d5918056a04a11810921457d2cc300447424965aab3004475a096526b100c4442cf54aad848d7ab8034b08ab2052a28078b08e239958015791848232d37015581848038d6a10498b1525100e658478d112100c46291375a915100cb50477c910a2052b28078b08e2399002ad230914b1a0074eaa23123aa583bc1c55c8c001a12111d44299680082359cd44aab0094831197941d5ba5c35ca056d0c00185281149ab9960120e608d3b2914100865518f44ad10118e12a9032257100864514d84acf100c444a0f552ed300448490b75a8d100c45225165a8f7100cac0c35de48100868490b75a8d0100c740c35d64803094509d7920d01100ca28d1b490f25994501d2408d0231d650214408d230810b388b9d189a090055a4e23227040d6710499b1541100aa20cfb4a0d730958015791848,
  0x1a8223a13532e92004c9d5c74aef08100b4d5cd19e767100b4cecd19e34710154ae1338db710088a48cf6ae1712ac044a8e341a5342e074eaa2312310088940cda2dd7508168bd07995b40118234a0f452eb00944848c975e8d2004a9d5878a6ee2004a655c79a6f050917a30079b890941d7a18056a04a81a57ab8034b08a83ab7918056a04a5522014aee321a58556034aec121e575a60342aa121a575660342ea121a520056531c79a6b0208088cd4d79eb7030938d9433be88208087c55769e7503895bc0c35b648118147c50b696763004475613626eb01850bd5c55a66c100c455249646ef008c8b288fa459312996a20057c8d012254b28078b08e0118e8184bbc914100869510b836cf100c46594974e91011ccb28478d112925c35d2056d8c05a5c3bca056d0c0008088cd4579eacad9d3818056a04a1008644a8b836ef3004474e16626ab100cab510c9c5e5011968184bac90f7100b4d6cd19e7175677818056a04ab4e35718056a04a60082552d243e27008d2a288fbc5893004eade0c9a5657008685ea89356301850ab88bba593308088be96995ab00895bc0c95b64f201938d9433be880104ebd5905a66700895bb8d34ae0d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 1, 0, 3, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 1, 0, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 0, 1, 0, 3, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 1, 0, 3, 1] 7 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 0, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x89758444bac619554110a6bf085363c429b28214dbf10a6e288069e43cc9c21de9810e13a207d29fc3ea0801e64e60ee9f5870efc437c5201af7b60ca9f58618a402fc9cc16d0400a81e584b3a701a648c12cee10a6d6d84ef068259d26059c89020c890429db02307a41183d4084cb883fc8240b3b3e041971073904834767c180ae00b17a50566e2822452c130aa208b9a403c24e000c9480cbf28058d0b023b1d80c0cf803395602048d00ced28063564001ab2001da5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x2864f10b71f589793b04f96262663eb12f278893a46c49c80a236405)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x2d4b130b6538085371c5832da16ca7f15c1e504b3cbc1a9b262a999609de010a40eb4159b88004dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (77, 0xd2fac29e55494852182132240d1c8927a749946beb41a395605afac0a672794066580b9b264f4f2f27a77093d3a700b648c4e2fad02e6e1816c9489ac9d84c691b25aeb39013648809b8242ad422153a2129a60493c9c2374e4f244a4311c9db08a079c4683ad2281ea1140f4889a9d24375d421478f906135083091a3ccd861deeb29013618799b823ccd921deeb38fe65b4799b8e264a701f4d3c8f33714799b283ccdbf1e66c78f75504799afc3bdd631deeb08eb34b4729552383c021c1e0d0dd6b6c6c07943583cb1a2eb18d175885fb70a345d6519bbd18c96e1463eba83054e9087b1d8bf7e501a1a162e833e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0x5539a42da6e216d3714b52f4a5972452cb92195b7588b009383377b62bf92295b758caa2296540551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0xe4a7ae7253d9322e901e935f4f2bb046ad6133be25099177e8f1e4b677dde3363c12101341ced8cfe7545b2356b089ab583ce99da869a93b399f4b1a0f0c0e4a8b672545930358f1c7c7ecbbb7546c782538787e9a72fb0d3548e66bc3b322dbc9bfb750d3966a6edb8936f9e29b1e08cd7a9c26ad60b2ee2681ab5834d35278683c343420fe1910f04cf1c0866bc413286df9916fbcc61fc6624fca3086a71819580c0d6385ddc062fc843979cf34bb87c85c0502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (54, 0xd5ac2069a912419edb9a0ab490c9d2e864e7d42af0e1ab5828d35226682ad6420fc5981ac6cbf62865e6cee419e9a209349d0252e680d0ce3929ec2035868f49b0a80d60c406b091df128101ac2c80d605406b072035824ff901876c67e3aa2d89ab5838e99e46733e95392a2d1c95160fcb5b47b77083ebb661916ddcf9ebec6edb873dbb839af5380d5ac126ad60c356b041c97ad4c8877e725eb4322df698c3f78c49f8e5c0500)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x110c9768767d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x146ac20864f2351ab072193b5146ac1ea3561151ab0928d584d46ac14a3560851ab0628d582546ac1aa3560b462268270a449457d2aa2be964e149da70a44d38527822560c5066c2a877609419afa9f467e4fa33fa09538131ee0e9e5b87412a70a53e08d3cb7129d73c54e259aa6ef4d1377b6e6bcd274d6f0e1d339f4e99d2e99f6cc4c7b8425f6b692ce1fa94f8254ab8fda316ea917d63c225609112b07089581529f048935de349392da479f4121c9768fa97346f677238c50d17d636898500462e03238421d17d6388df3cd4621f222f9581151a9c898502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x138548e9c4bec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x44ac34a7dd2058a4062c3341d5eebeca7db775736ea29f6de554787622561653eefd2b716c55b8b64accfc755c7ef29f6fb5599f94ab8fe353edf7aa8f105531b7ea8d3d85469ec889433951a7aea6aad2546a2c2a3516951a8b2a8d45b535e1824d1281268942a6aad6546f5a29f0efd51bd6aa7c3c1535e1a29b07f14b3f16a40e04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x5b5e922daf4956d7b50b6bda95913b2ad4f49566b5deb4a7655a9ed4ad32b1966b5fcb24ac6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (83, 0x1f54a0cfaa5087d52813ea9410ef75dc77bae6d5f76366b8b43439a09a1cd0c62680166b9cf359db49abeec8d4ef9131319cb35c5ad9adc5e3bdd351dee98b21818d90c0c8c86070643038b2181cd8ea26ec8607463a89cb4c6a8da5a8b8d2d45d696f5b34b7adda1ccfa62680368baf19898d0077ba943bdd4762f10d3178875a1cd00d0e685313403335ce7d9fec5cce7528665a8d1898d159ae2deccb52065a94530dd08d94d7c6c3742564b5b3321811d90c0b6c750ff636f60313b2718bc43cc4ec9e61ba2330ad90583852cc1c2976020daae90c317e9eb4beeec25ef85e2f7c2ed79e1d8bcf0e03e7b03aedd59d73e180ba43645cf85fae1d8d0c49f36b7c1ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (63, 0x40fb6ce04a1eb0138d6805c6bbff2329fcc748fbf0897ea1c9bf3bbe9f7e10efbf0887d2ce9be5e0f9f10a66f7eb687b31dfbccd8e9ebea1ef476cd799b22bc86a0de2e8f2f0f4cd77cee7bbbbc05d8a6a6ed70f07629aa3ade075d5ccc6dc5469757330b9bce91b8bd8ae6f1ae7492abba17545cecce2dc546a737c04397c7a1c8f07ae3f0ef713b95b876e6dc0e364dff31c6f731db74f95db8bd8cdb3a4066b78736815ddb18cded7c6686c9a9236319c1af8cd2d8cfab6be7d1b64d4a5b19f58d7cfa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x66b780cc8773e62ea1f3074cd97fa3ccba6a0e5b6c752db64594719f39bba5251c67b27754f94719d4b3c61651c67327754c95f0994af89be54b08d2a584594719c49dd51653a8dd29decb94719e39bba4251c67727754a9323344993e8e4c8cd3264fa492a337c953eae4a8ce1254fac925a92492d4a592d6e0c96c1964b5b448fddea44cbcf21f63e9072f947fd4d23d854d1d3eaa8e20e346ef95e34e3d119f72b8c778745ee9022ce63915663b76b877c53e0f5ceccc6eae6717039d239bc6c9d0b736e76661703c0444fe075c7e1e0e1dd517038d744a15dd51a8d2a8d46a546f62aa37b1a23a6a911d3538852abc3f075213d73b0bd36983e1e7c27ae521c849abdf1ac86f720431d5fa178cf50bcfb58562d5c2b16b213d8c708c1c683df5541997ca0a854d047534),
      (20, 0x6afbb1335b8da6a81733af7b5983a5ecbfd1d673c5d0d2e10c697086ce1d5aa60e9752ff46f9bbaa935f4d99afa6cf36f57b66b7184d4e44e69c77f33f6cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1496
