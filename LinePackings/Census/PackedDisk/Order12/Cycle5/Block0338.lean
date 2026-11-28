module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0338

private def images : List Nat := [
  0x7188012992a5a2990a06055ae4dd65340024118f552f33384022911a4aed128c023aa98de6d71880129948da696188012a747de2991902051aa8dde564c04508d4442ce4484aa00cc23ad0128c023a099daad858ce9804c22a8881902049aaa5de585848900ca2328e330402220f95aab40a06055aeb4d656188012a32a5de98818615a6eaaca9a018615a2e9aca91208032a93b45ed1200671153646f465804508d2442ae85cce9804c22a889818455a3479c691dd357326022a278184022256a3dab6c848a00ca23ad0012ca8be833b6489b004508d4442ee012cc9d5c34ae0603004508d2442ae718024119654675808c023ab69a56dac048900ca232ce1280461a1575e4804048900ca2328e12004519d164eb7029840522e9a467202ca646833be4848ef574160349a5b3004508d2442ae93ef13d1496100293e913d9496100250880332d54ce2fb01023368b2be33012ca8cd834d5c60098674ec54c68a138066111454af0128c024249addaf32002511d165a7571880132b68cd2b93448a00ca23ad0629c405a70aa467934d0a804e22ac81400671149652f2340024118f55a75b02b03366f2ac69050c2441c55de6c154067114964af043c4aa00cc242d20588a9b1c34d6066088033ad55cd310504a920c56c2ce64c04508d4442ee0394464ec33c68873004508d444af01208032a51a5ded1208033153b522f011023424baddaf01102342eb9d5af338024119455a3385448900ca232ce41802511d165a75338402221495dab0118a151d1bcce99204aa00cc23ad0531c405a70aa4671288033995b4d31120c023a13b556db40ce9804c22a88b4048900ca2328e94048a00ca232ce818024118f55a75408068118b75a740190254ab1bbcad1288033293b452f120c023ab1b4d6d84848a00ca232ce1010454a076deae010488198b752f20088882a477de8c138c023274b452b140c0231d4b4d2b544046090e34ad4550046090e342d2718801327455a29958488008e3328a601c615a70aaca974cd0b808812a8c8a98405e6eaa4678a98405a6eaa467a298405e2e9a467aae691d9d161006a298405a2e9a467048488008e3328a7d04890090332ca95c488008e3328aa48488008e332ca550489009033accbc8488008e3328aa3c4890090332ca544046090e34af47cad13d14961002aba691d991510069da291d18f5100633840242f4449ab5518405a2e9a467a28046090e342f2a28489009033acc550046090e342f2b48488008e3328a950488008e332ca756691d99151006b4e291d18f51006030467115044af404e291d18f510069d6291d98f51006bce291d18f51006,
  0x10ce6091454af00104a61916742b2101483119075a74000ce2090c54ab0010c263a0ab4d35200466290eb523201054519d664533010ce60916552320104e6229654cf1041c034aa2434ab301c2252ea64533102062224c551f7612ca03a62342a901142652e674d311008a33ac8855b33005022ace6553301182552e893cf1008c443aca855b300904342cc74d750118a03a62342a9000c223a8a645337119002ac61229312240552e4644ef018447224c8557710208219ca65a75612ce02a86122510104662a8eb4d31019c4142ca449b5009443224e855b70118e02a861225112808b11d4644f30004a21a0c74d3520142652e674d312018e12a8644af1010c263acaa45330088a33ac8855b301882732c885573508086121674cf550900652e474cf10185022ace6553340a40552e4644ef20182552e893cf1011cc11a0a44af5300447224c85577100c443aca855b32004662a8eb4d310104c52256a44ef3020223aca64d35101443224e855b710104342cc74d750088642a4e855b7000823328874d712004c52256a44ef0104a61a1674d352004a61a1674d350184c23aca442b30088643290549f7100c823aca652331008832a4e652373080e2220c54af51180e2328854af1100c87115065a740104c419ca85ab30104a3220c75a75a3a691d9915100690910a808e332ca9d2291d98f51006328801526d7de2969a4fa805022ac8b0806722056d64a13e46055b04dd6504dc615eb06aca9059c6156706aca90458615e6eaaca90518615e2e9aca93204025a938bdab32040252f38bdab5518405e2e9a4673204025251bbdab3204024ab1bbdab138c025ab19a56da99d68804c22a4804d8455e3479c6998910b80ca2328e13080356cb4ce2f13080356eb4ce2f138c024ef14d56d68912b80ca23a9069a179804e22a8813880356ed5cd315458405e6eaa4679808aa08cd442ce02046742456de8a3004891191552ce6008aa08d2442ceb3a691d191510060184883ac55ce8c300488118f54af4b52291c98f5100675a691d1915100603a691d19151006100cca110f54ad0a5e291c98f51006052291c98f5100680912b80ca2328e130c02526fbc52b3304022251a3eeb65004508d2442ce]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (64, 0x111bba011504111bbb111bb910b6c5111bb810b6c710b6cb111bc0111bc110b6b00fc77608a90a0e1bc60e1bc30e1bc50e1bb40e1bc40e1bb30e1baf0e1bae0e1bbc0e1bb90e1bbb0e1bba0d138e0d138b0d138c0d13840d138d0d13830c1a2008cb8e0b4a4e0b4a780b4a160aa6fb093d76093d7508a98408a94a071388061734061733051bca051bc2051bbf051bc1051bc0051bb8051bc901173104138a01173004139101173200138203890f0200e5011735001389011733011734001388)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x111bc408ca1615138d111bc9111bc20b29760b294a0b29840b290a151391111bc5111bc30c1a1e08ca7808ca4e0b4b8e1dc77615138c15138b161bae161bb31415041417301213831c36c01b36cb1b36c71b36c51c36a81b36b0193cdd193cde193d771a26f5193d75193d761826fb0388bd1700e5161baf161bb4111bca15138a141731133cdd121384)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x161bc6209a201f138214173212138e1e090f161bbc22b6c0111bbf22b6a8209a1e21a6f5133d7720a9761f13891417351e08bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xe1bde0e1be10e1bee0d13ac0d13a30d139f2d99df37e4b73359982a45d40b49c731c6e93615b52f98e42e99a52e99a335e0bb34e2e03359972e9b4b2e9b493253ad0b49c40b4a0831c9f630480f3048133048143048103048110b4a072f93712e97252e97232da8512c68632b53f02a45bf0b49c829c622051c01051c02051c03051bf6051bf7051bfb289b6a051be2051bdf051bf2051bf3051bf4051be9051bea051c00051bf5051bf1051bf8051bfa051bf9051bfe289b56051be3051be0051beb051bed051bec0413a80413aa0413ab0117420413a70413a901174001174104139e0413ae0413af0413b00413b10413a00413a10200ea0200e70200e827080e0200e926068825868f0200eb248766238c28238c2724876524878f238c36),
      (10, 0x3d08bf2e9b4c3c0e883b88313a86a20e1bfc39962d0e1be43996293898ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x51c4e051c4f051c59051c5a01176c0413f80117620117630413ea50087901176b01176a0413fd0413fc01175f01175e0117610117600413ed0413ef0413ee0117660117650413e90200f701176f01176e0413f34899c54ee2e5489b624b59d44de4f718496a4019e34cbf974019d94cbf9944f08c44f0884b6cb94b59d33e35793e357044f0661849694fd6a44a578e4a57884a57764a578c1849684028544cbc6440283f4cbc6848a82d4ee72848ae024b59d54de4f818496b49477249476f4cbf8a4cbf8d44f0934b59bc4a578b4a577549224e49224b4897324019e44752a74623d7451ed04268791b512d44f1021b512c43bf3243bf3043b4f543b4f342687e1849514162ab1849504026954026923f3f1b3e434740268e3f3f013e4342),
      (74, 0x59242501150d01150a01150b01150c01150f5842cc5724b94cbadd4cbadb40285c40284c3615b34899c356c76556c7664019e24cbf9455c79755c79c3e357555c79d55c7f155c7f855c7f94028534cbc5d48a82b56c7c656c7c756c7684cbf8355c79f55c7fa49224d542b5253c2d843bf33542b3a542b8653c2d74026943f3f223e4345051c63051c55051c51051c4d528cab051c580117690413fa01175c01175d0413eb0413ec0117640413e851084001176d0413f2051c62051c54051c50051c4c051c57051c6c051c61051c60051c64051c65051c56051c52051c53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4cbc66193da018275a193d1c193d15193d16193d1749224a1b37131b37121b371143b4f618270e18270c193dac193d281b37391b373e1b37321b37335da6971b37351b37291b373a1b37281b373f1b373450087a193cfe182730193cfb193cfc182729193d8b193cfd18273f610201193d8c4924f21827401b36ec5e93991b36ee1b370a60afde193d481827a628971e193d4b1827ac1827f05fb0e25fb0e11827015e93a0182a43182a2a182a70182a711b36bc1b36c31b36ce1b36d01b36c21b36cd1b36d61b36d81b36d51b36aa1b36ab5da69e1b36ad1b36da1b36a61b36bd1b36a51b36c41b36ac1b36d91b36cf5008c3193ce11826d61826e62899ad193cdf1826ca193d78193ce01826e85c80df5b89ee193d794924e91826f75a0234),
      (10, 0x65bad66417c91827f163283a182a721b37436290fd1b3745193d9f182759)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 7 111 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (86, 0x4028573893b16c0a110b28fe0b28b44028416b20100b28bd0b28b24028400b28bb0b28fd0b28b338939129a0880b28bc0b4b4840285d40284d3615b76948303893b03893ae2a45b00b4b2f29c6823615b92487916a24b565bad7632846661d3b65bad3632847661d3d4a57bf4a57ac184abe4028424cbc6a48adff4b5af6184abf4947714cbf8f4b5ae34a57ab49224c1b51771b517643bf3143b4f4184aae184aad40268f3f3f063e434469482669482569482338938028971f48ae204b5ab9184af4184b1449476428999f4b5aa96948244922425fce4b67b4e3184aa768cbce68cbcd67b5fe67b4ac184aa6184aa55e93a1184be6184bcc184bd0184bfb661d3e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x8024b365bade7fa5b07293642897165e93af811bbf70d3706f929b1e091a1e09071e09106d05c28024b265badc7fa5af1e08cc7118ea4ee2ee7999c87719c84cbf967c62ee44f0877ab567783f9675c76e4a578d783f8977282e4cbc637113824ee7337999cc49476e4cbf897ed78d4a578a4922497d93827719cc7c673375a2497b9ecf79a68a7ac34043bf2f79a68979a82e783c6377268a7726893f3f2f3e43407118ed70d3516f928d7298e32899a476e2ea70d353289b4a733bd575c7ca744812733bce72937028972471138970d36a6f92921e08bf1e08b71e08be1e08c11e08c26e06486e06466e06456e06476d05ba6d05b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (69, 0x9730509630439026560e1c6b0e1c5f0e1c690e1c6a0e1c5d0e1c5e0d13f90d13f60d13f70e1c680e1c5c0d13f595cb5095cb4f94bab793533391512b92689c91512a9026599026578f96c58f93590d167f8f946c8e98498d18a1881ae2881ae1881ae0881ad58c1ada8b132e8a91938912eb8912ec8912ea8512df0e1d980e1b2c0e1d970e1b2b0d16a40d1334881add881ad4881adb881adc881ad3881ade881adf881ad6881ad787014387014286085a8512e98512e88400d30e1bff0e1bf00d13a683937282875a82875982875e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xa034759f346291371b91374291371a9137418d25aa90266d9e273a9137569137559e274191371091370f90265a9d21df9c218c9136989136d49136979136d38393659891948391cb9bb0e09bb0df8391c691517d91517c94baba91517591517490265b9a458e9bce4a8391c59a458d99cbcb989191)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0xa2064ea8a64da8a64aa8a658a76104a76105a6f58aa5e10490264a90264da40b78a40b77a308b1a20642a20641a105b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xab1aecaa13c5a913c5a913c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 0] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb01250af8635ae0dfaad18dfac9251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xb40635b398dfb29250b11251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (65, 0xbd1c85e1c5ebb99209bd1ca8b6b2adbccb4ce0199edf4d93df4dc3b6b2c3b6cf2fde1989dd6915dc6980db9963da1307d9934bd803c7d7836bb80361d2cd78d6dd62d54025d2cdb7d2cd87d4c728d3999dd2cdc4d14727d04af2cfbbe9ce83cabd0d08cddfe6b9f5bdcc8336cb1997c2996ccb198fcb199bcae4efc9c6bdc86402c745f6c6e293c57245c453eac3402ec2996fc29975c164eec0c606bf1238be472bbd1d9ebcd3e1bbe403b69db0ba98e1b99239b80559b70d58b71da4b68d5eb59dbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xe339a3e597a3e44dc7e20406e3114ae20407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xeb46bdeac727df4dc4e0199deac72bd803cad2cdc3d2cd93d3999ee93be9e8036be7cdc7e64f2f)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0338
