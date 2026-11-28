module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2431

private def images : List Nat := [
  0x500488da8e349a550048bd24e341a5b9804ac1c8129937314281017a20d2122ca3008fa45931490a3008fa459634a0e40817ab08a342ce408159b08a12292200cf6ae1733a542004b8351633a122004bbb51433ad02004bab512342482004dbbd5412250200cda2dd710112b2a8e341a510217a224c339650104871a165524d35e0e408159b08a0288e408d365617aba121aee0321a5359d02004bab51215110200cd92dd6700d09daaa121a581804ad9c812993101569228e23227b39941a66022a2714004bc90e33154038c29b0968215404846a28904399633802bc24c229141490a81817a308e0398481857a2912658804cdd4508d0730804d616508d2b29953c660239230388a818566511213006a290e2425702846611d444a1712004b2992341d514804a2150339960088c819d455a6901804ac1c8129930314271015920d00494261015820ce550808d992408ce628809d9d4408d0a28808d992408ce9b1d71a6a03416564e36011433be8833a12009056de8a011d611a096526ba3142bc90e200d012216019c55ce8c95d4261015820cea494261017820cea018471857929109818471857a29107018481857a2912001847185592910428527d2c401a0d8008e4d6c253267710104d6ca11a4d75a06610159204a6514271017920d020151ab268b3ce39b936011833c68aab933011833c6ca302125090eadda51011271a0ab51a51028a8190cb49e51028871a0ab49a5122f0200cd5d5d3012ee408d3aae0d122ca3008f8cd95202cf9aa28a34e3202d1aaa686bce348d7275e056d0c0012f2309117d5ab33a6c100898d95475533011833c6ca12a6c300914d5d7012f4309117b64b83935011833ceca7314281016a20d20397511a092b6f21228a3008f8d99301154309117da4d74d36011833c68a0118e408d3ada0b0091661150951e7231c0bd15381848b3133011c71aeb0011c692854b410d0328471857929101224a81817a308e1424871817a288c73135012071aef29b135011c71aef003133011c71aeb05328271017920d083a4661017a204a0398481856a2912b3933011833c68a9b14271016a20d0102b3611d0bad27302d44094c9c5e5aba06610179204a102b7819cc9a565102b35118eba627b314271014920d014175019c54cecc0314271014920d0121b501a055ceceb3a06610159204a10277819cc4d5651027741a0e5d5a50123712a493bead201d79b2a682d2333af02004b6c91448eac85dc79a8800128e408cc9da0b12a88200cf6ca1712250200cd5ddd55524261017820ce201cc9aaa685d2375606610179204a201958aa6675d23009567118895227,
  0x58ef2756056a0c034a0e1008baa5962015165a68a3ce364e37011433be8864c808d955718480088e91a16626ab340026de4e22914340026ca8e2291601046ab1d644a0b33802ada0c2291212806bc90c23a15101528190ca5de5302125090eb55a512006bca0a231d512806a224c23a171011271a0aa5da5b31d51a660341650121711a49aadaf12216019c55d66c64d4271017a20d0011d511a099aeed48eb0659c55c8c0202ef55228934e3202f1552686bce3a454261017920ce9c54261017a20ce102ef44aaa89da5202d1ab26853ce348ef0655c55c8c020191ada6853ce3010488aace34a8d34004ad9c81299334804bc1c8129951025771a0a451a501048b2a8e3424d6394281017a20d2b3234011433be488d9427d10c200d27d142bc90c200d005aa923a6d58cf19b1543c6e0121e5342f2009056be8a32254009457c6cc01a8f50917696330119312ac9a9e2f4ba171aea0349a5042ed11a49595f433a76011834c68a04d31232cb19df473276011433c6889b236011433be88731543cee01222501a8d84ae8795631008ca2ad07266701156309138be8d1228a3008fbc5930115430911b3e4d100d044aec755650118e408d3ade0b0115271856a410d100d2a290e85da512250200cdbadd512a48200cfbb615100d0a224c75d65009146115095de7031523c6a0121e5941142b6e0129e722a8c40813b38d0008cea2892859893225050815b388c13a76019854c68a01154309117de4d008ce5119285aa9a3237011433be48951026de0a200ce03234011433be48341cc100899d95433acc100898d15201194119c98de6b95142bc10c200ce008ce2328b85a6935c026c24e22914a31523c6e0121e535402bba0c22912150069290c23a17150069220a231d735c04ac1c812993101d791a0caa565012d112a8999ded101d551190ba667a314271017920d003933232cb19e3412995011c79a6f000a9122acd79e697dd42ac90c200d0050468a8924399615c06ac10a231d315c047c9103315415404bc10e3315291804bc1c8129958b142bd10e200d28dd4261015920ce980d0abaea121a5142f5019c55a66c14a17019c55a6ac15e15019c55a66c13275011c74aef004669232af38d779b14271017a20d012ad3011878a6ae05a8d12247795708d14261017920ce15953011878a6ae]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 3, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3e68613d69351c54da3ceb343b342819686323cf8d21d2943a6740392634384da537afb23128f13063d72fe94c36ac3b34c0df359def3128ee34b92933c4fd3221f03129873063d62fe9602e2e311eefbc1eefb20ee856186fbc2d71ff2c73642b8e830446f02acda5292fb209a98a09a98728689006696027ae310446940446cb02e3d626aab225c7c624e72823d34421d29b22077c21d2b5208f321ff3051ee7301ee6e81ee7361c54e61c54ce1c54ba1d84b21c52861bf1ff1a0e83196856186fb21767d8166b3415e93514b428132ab20f52b5126728110f321004b20f52940ee8630da6340ce7400b4f8d0a3a9509a8f209a8ee09a8f10668ba0844fd07a1f006694c052c3b0340d90446950446cc0339290340df02e3d7011def00e7d8),
      (2, 0x3fba953e6862)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0x41e85a4067264067be4067ba4067c0052afb02e8f502e8f202e86e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 3, 0, 6, 6, 4, 1] 8 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x843f70843f901330e44c01e0843f801330a03440403440601330b013e2e41e85843dc7a09a8c309a8c2425c7e066949052c2d0446960446cd02e3d802e3db02e8f300e78f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 6, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 3, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 6, 6, 4, 1] 5 20 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x480710480712470abb460c39480711470aba470b09470ae7470ae6470b07460c2e47077c47077e47077b460c2045005b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 6, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7fbfe27ebbd37dd9ef7c60cf4052047c60d44067694067897bb3cd4052b04052c24052e64052d94a453d4945527ab0d07942e07942e37841e06c648c6c648e7743fb6c648b6c648d76b93a75ab8a75ab8c749fd273ec5e73ec5f7232dd71e44e4067614067817099e44052b46f4b7e6e3b4e6e41e76dbcca6c64906c648f6ba4f56b9fd36a281b69487b69487c40677368d9d8673df24052cf5f4dbe5f4d8d5e5d5466f6d7651b3264cae1631270625b3b61dac1600ebb5f4db65f4d9c5f4d7a5c31115c3d605e5d505d76dd5c4e6c5bf1c05a403b59725a58402a57cd7a5684565503f25503f5540356530ba8521076510abc501c8c501c91501c95501c8b501c904f35c84eae744eae784b1f8f4da1004053f84cd3fa4b245b4a460749460c),
      (17, 0x8932ba883a6a883a6c8730d486e7368454ce8454e685e6318454cf8454e783a826823e32823e3381469481469780a9bf4f35c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x8de06d845e8b845e8e814f7a8b4f778cdf978cdf9b8cdf9e8150568b504f7dda7b845f1f845f268a4900)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x5023e85023e55023e65023e95023e79f5b435c310b5c4e689ee6c25a3fe29d4b1c5c310d5c4e699ce3719b9a4e9acd9d583d35845f1a845ee7845ee9845e8a92d04f845ee88454ca7c60e48454c999b8e27c60ce9850e397439a96521f8452868452879550de94c3997c60b48838b193d0e25503e792d3f69112a19112a290922c8f1b2f8f1b338e1341)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4066cf7c731f7c73227c60d07c60d340520ebc615e84548fbb4351ba3a1a406788b9af6bb84d444052e5b7b5aa793f2c783afc7942e2b51f3e9ee77e9ee77fb6b3199ee76002e48d02e48bb1b00575b5d674a4f375ab90b51f42b4ebd873ee78b32e04b2680a02e48802e486b1b009b0ae90b0ae9fb090019ee7849ee765ac4c2f64cae09ee78561dac221d2c0600eb85e5df15c3d57af84bfae767cadf614ac4c3064cadfab710d61dac021d2bf600eb95e5d1a5c3d585504c05503f4aa07f22acda8a92e854f2f8a09a90ca68fb35107f6502fbb502fbc27ae3d502fbd4f2f9c4f2fa4a82e3a4f2b74a7224ca7224ba68fb5a7223a5023d45023df5023d6208f75a68fb4a68fb2a501c3a41caaa314934eae97a29e86a291a4a1c609a0183a),
      (48, 0x4066fac36c6115e9ce4f2f98502b954066c5c5e15f4066c9c8eea015e99fc7af63c6e71e7c60e640524215e9cf8454db8146994066c7c5e1557c60d14052094066ca7c73207c60d240520bc4601c845490814665894ee75035d8c36ec7c2dcae893259883a57c168618454dac049e0c048f983a83c823e344f2b80bf423ebf4242be23a14066ccbdf31ebdf321bc615f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0xc36b5ecc223f6c699fc8eea3846ef7845f22814fc0846ea1845eef846ea4845ef1814f98814fa0c8edb7846db8845e8d814f79cbdfaccad068cad056cad055c95f21846ef6845f21be23a3846ea0846ea2845ef0814f9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5023f2ed2f87502fb74f2f90ece6069ee6cbece6159ee6cd9ee6cc7943039ee6c69ee6c54eae9cdd54e3d846b0ece60366f689ece613ae768cebebaf75ab9273ec6002e9b5dd549102e9b6dd5492d84667ea5ad95f4e819ee7709ee771e960825f4e7b9ee7729ee774e8388f9ee773e12e90e74af05f4d1e66f68ae6e38d6251a95f4d18e56770e4ede2e39c88e2e655e12e8aa722425309d0e02262e022635023ca530a955023c85023cbcc224f5023c95023c7de2317dd5ec7dfd6ded4b614359cddd4b622d4b4b6de22764b220ddd546bdcc794d84fb6d75047d75046dbb50bda9859da9860d9b437d8467dd7472fd6183dd4baaad5b95fd4baabd3b95c5f4e9bd2b88fd1cd2a5f4d3ccea932d0dd66cf36b0cecb6ccd60fc530b22be34a5),
      (24, 0x4f2f919ee6c94eaea1dd5f23d84fc1f0ee17dd5ef2ef6bbbdd5ef3d84fa2d4b500d4b501eeb49e3fba1a3fba193fba294f2f944eae99d4b4ebeeb49da72246e022695023f35023f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 3, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2431
