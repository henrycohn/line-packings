module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0773

private def images : List Nat := [
  0xb080fac90c22a27a89167181251191ab9834cec022a2761a0a200579228f951e022ac34c586bc9e022a834c586300547309242a37600947185252216849477de8023123619ca20057822545de26752434b08050090408d463a768008e408d2532965009682054619d37daa022a476c1025009582052619d65091661012819d512a4e30097a313165e2022a877c902342e4009156c9ea9204dada0033965b900fac9461220d780979204a61a15b80958204a619d38dde022a876c9025091461012819d6900978204a619d57de2022a834cd869009582056619cb9d9834c680229e795de022a834c5865009682052619d40308e30912542b65d8137184c2221504c516180e41154120176c0ca23a751200d7c8ca242b7018944094e65a71b3222011533be88a3620122cf3cd443480f6a05022a9789eca951897100275662011893c6ca3398810091b2a92201c99b2c68556365622011533bec84094f952c023227440567181251194758d04081461152010559b8ca441b79ae26756c34b080bc9e01228d3c544a49e0122cd3c5448bee022a876c9026ae66856c34b88095de01228d3c54491a84009106d9ea3400d9204e22a97018924094e652371290c200d283ab69aea675a056a0401214e30092a323633988100938aad49ae2675a834b08033988100968aa9233988100959aa3633988100969aa34440557181251196836e244a877a880646c022a877c902658ca20055722127585361810411547585461810411527545361810411569d8516180e411548d8546180e411528d0166184a221d35d45371810411969d80b7184c222158d8136184a221d5b4c516180e411549d4516180e411568cc566180e41154b44546180e41152120177a890332b3ab6e2442477a8801200fa289033277740d24081661154754d04081661152650ca200567221274c5661810411541a66ebd591510061ced0aadc9610063cecaa45897100265a22011533be886d220122cf3cd444c6e0232877c9421ae70bd5c961006ab222011533bec8819881008e9aad4820557181251196a30ca20056722121a6acb4dcb818041aeee4d60d918043398810093b2a34342440090dbd1ea322440094fbd22c440d250816711948205671814511933598810091a29f280089ab98255a6703ac811a13aacad03a0811a55bacad059c811a13aacad35988100938a9f4a2620232c35cdc6980898d982551e71514e300978b133052c8119d19acad6a05681814511d3052ec22a3279c69aa05671812511916266023ac35d606638ca2005782254052cc22a3279c69838d240816611541ceceaa591510068a660232c35d5c6,
  0x33ad04081461152b45e022a876c9020115671852821b59204d7d6c034165121ca200d59b236121ca200d69b234121ca200d3b32346009671852522157dea022a476c1025ce26756c34b08030053ab090429f76d6e2442477a8806daa2442477a8808090c200d35bad46009371854522168090a200d6732921a6b0badd3610068091671812511944ce20232c77d14275a62011893c68a4095781814611d3ac0cb9d9c20118980916718145119341a14508167119305a8c22a3279c699204fbd1460119199009ab1c2342eb64d2023ac35d606a4520232c35cdc6890099d98233aab71a4a200576a291919d440816611518cd20232c35d5c6100d7a2890731334095581812611d6331c8100959aa366cd66856c34b880331c8100969aa34740cbada40121a5331c810093b2a3412a8e300978b133a204d7de403416541a12508167119433288100978a9f28d9e022a876c90290090408ca63ad5b204d7d24034165a204dbca00339659891671810511947a04dbd24034165980957184c522177de2254a874b080951e0122cd3c5446dde244a878a8809090c200d05bad4332c81008e9aa34700958184c5225780915718125119651013b31c2342a9b00937184c52215619ca2005682254819d24081661154a891371810511967d22022ac34cd868090a200d3732d4332c810091a29f255220232c34cdc654660232c34d5c6332c8100938a9f4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30920 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (53, 0x5d20c19906c18d6cc08d28804a5be05d23d05d20705d20200c69300c69100c663171bf716adef15e6c413d04513cb2614632c05e6c313c72e0219440215820cc6081213a911e12a02194205e77d0cc55005d2de05d2c910a27b0fb4b40ea2880d2dd10cc60a0bc60b0aa2b3099eda05e78608d4dd05d2df07bae707a31803a3c805e77c06c6aa05d2dc04a5c703a3ff02153100cfbd01349d0135b200cf9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30921 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30922 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0xc95f00c89222ec5522ec5621353b20bed42429c22429942429921c1cfc242a9f1a921e012b6b012b47012b451f63271f62c01f632f22ee722367f922ee7321353f20beea20bee11f63641e67f31d37ac1c1cfe1bc5ed1a921f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30923 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30924 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 4, 0, 5, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4e3c1c4d45a74d45a84c9b794b9de24b9de12a921b2a921c4045a04045a1489bea489be94a129a49536f489bb847b7b646539b45507b44462643f59f3cc62642c6e03cc5c628129a4117c74045612712283f15233cc5c526921c3e1de53cc5a62712333d1b7b3cc5a52692133b94c93b94c827122d171bed3a25ff39922a269226368a15368a133688363688342586fa2586bf3887ce3887cc37869f368a14368a123688353688332586f92586be328dac328daa30061f328db4310dac3006212e86212e861f2d859b310db5310dad3006223585e03585de348593328ddd328dab328da930061e3305e5328db3310dab3006202f85e52e86202e861e2d859a2c85972b1a742712322586152a9211291a76281560271230258614269227258619),
      (51, 0x5cbc1c00c5a200c5a55bc5255761065a50c859354358bee458bee300c5c300c5c55760ac56e73b5237c05237b200c5c6556fb25237b74117c63cc5c42712293f15223cc5c326921b3e1de43cc5a32712343d1b7a3cc5a226921254162f50c5ba27122f171bec50c59f39922900c62653539b5237b63e1de23cc5a74f12123d1b79513c1c4f1214171bea50c5a04f121b2a92142a92122a9213)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30925 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 0, 5, 4, 3, 1, 0] 8 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x5f06c53585eb3585ea310db2310daf3585e43585e9328dde310ddf328dae3305f03305f45e0d88328dfb328e10328dcd3305ef328d92328d9d3305c2328dfe310db1328da82d85ff2d86092d860a2d86072e86505d8049)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30926 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 5, 4, 3, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30927 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 4, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30928 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30929 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30930 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x6487cb6293c56393c56293c86185db609303)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30931 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 7, 4, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x67154e6626c7489b8c6626e36626e46d22ef65965f6715186596546596676c93a66596586596636595ea65966c6b92166a874765970e699b33699b2f6893416719386594bd6627216594c1489b7f65949666273c65949a6596cb659360)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30932 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 4, 0, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0x6f27d86596576596626595e96f276e6594be6594c26594976f2a256f28246e9ef1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30933 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30934 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 5, 4, 3, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x72930071120e7092e17092e0709304)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30935 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 4, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30936 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 4, 0, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30937 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 7, 4, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30938 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 7, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30939 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 4, 0, 5, 4, 3, 1, 0] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30940 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 4, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30941 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 4, 0, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30942 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x6487d0858839858838858a19858a1d8406176293b96293b76293b86293b66293b56293c06293bf6293bd8313b97d9bdd7c9b7382a6e56293be81b6d77d9bdc802de27f1ac976a03b6294037ea07b7cab0d7d9c4b7cae0f6185d97b861c7b861d7a85e8799ac978130d771ed1769612751ebc748d9b7385ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30943 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x88a0a89d1bdc8fa2828fa2997696118720b48fa5798fa5788fa5829cc7c09a66d687257a9b9c37969e50969e4f67154998164b91e7ef9a6691489b8f909dff8017219a66de76964599136e9597518895438313be8fa28e76960a8fa2b798163d8fa5868c2cd0939b4c8fa56c8c2d18969cd810a31e9594e78fa2788c1b2f76a03c97a02176a057939b4897a02297a02a969cd976a0489594e976a03394a06a87201b86a06d939b479216cb92170e92136067193a6719348f99388f993c8f99318f993b91e32a91e3278ba76e91e3298c2d1a91e326489b7d489b81909de6909de7909de8909de98f994d8f994587229a8722954c9c004c9bf58f993e8e1eb34c9bff8d1b9b8ba74d8c1b338bad498a59f289134188956888955a8720b086a06b),
      (21, 0x67154f98164c98164da34c268ba76da2e747489b8b909dfd909dfe9816118722994c9bdca11dfe8ba74ca0674776964d8720af9f1b8b8ba74b9e4c2688954f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30944 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30945 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (83, 0xa4cad7b3a71fa4cad28722b18e1eaba4cc93a4cc8fb46d0ab0e7a221354520bedb8722ae872293872294012b64012b43012b42b2649ab3a7218c2cefb2649cb16e728c2d1bb0e7e72135478c2d1c20bee88722b28722af8722978722988e1eac9d1bddaeaa34a9e7327696108720b38313bfafe6e07696098313b815e7327c9b72aeb17e10a28ead6a5610a299802de16e9ed176a03a76a0328720a07cab0caca4417cae0e9cc75ea9d987a53554a8c946a8c9448313b7ab2a347c9b71aa5ca5a8c94aa9d991a9d98810a282802de0a8c94da751259ca23a6a930d7cab0ba6c22207bae307a3147cae0da52b27a4d12301349c0135aea4d122)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30946 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30947 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 5, 4, 3, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xbd12e18722adb71e7f840615bc1211b8920eb99215ba9a74b61300bb459cba9a73b612ff909de0b9921d8722924c9bf1b8921ab71e824c9bf0b613498895608ba076840616b50633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30948 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30949 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 5, 4, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xbe05eac41ee2c31612c21ed1c19ac9c0061dbf05d9be05e8be05eb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30950 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 5, 4, 3, 1, 0] 10 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30951 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 4, 3, 1, 0] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30952 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 3, 1, 0] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30953 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30954 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30955 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30956 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30957 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30958 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30959 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 4, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0773
