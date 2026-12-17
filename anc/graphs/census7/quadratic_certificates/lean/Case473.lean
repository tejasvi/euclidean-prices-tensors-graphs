import CertSupport
namespace G.Case473
open G
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def s : Lin := [(2,3), (4,3), (5,3), (8,3), (9,3), (12,3), (14,3), (16,3), (17,3), (18,3), (19,3), (20,3), (21,-25)]
noncomputable def edgeSum (ρ : α → α → ℝ) (v0 v1 v2 v3 v4 v5 v6 : α) : ℝ := ρ v0 v3 + ρ v0 v5 + ρ v0 v6 + ρ v1 v4 + ρ v1 v5 + ρ v2 v4 + ρ v2 v6 + ρ v3 v5 + ρ v3 v6 + ρ v4 v5 + ρ v4 v6 + ρ v5 v6
def brootf0 : Lin := [(2,3), (4,3), (5,3), (8,3), (9,3), (12,3), (14,3), (16,3), (17,3), (18,3), (19,3), (20,3), (21,-25)]
def brootf1 : Lin := [(1,1), (2,1), (11,-1)]
def brootf2 : Lin := [(12,1), (19,1), (14,-1)]
def brootf3 : Lin := [(0,1), (2,1), (7,-1)]
def brootf4 : Lin := [(15,1), (19,1), (17,-1)]
def brootf5 : Lin := [(13,1), (18,1), (12,-1)]
def brootf6 : Lin := [(10,1), (20,1), (9,-1)]
def brootf7 : Lin := [(0,1), (1,1), (6,-1)]
def brootf8 : Lin := [(6,1), (8,1), (12,-1)]
def brootf9 : Lin := [(12,1), (13,1), (18,-1)]
def brootf10 : Lin := [(13,1), (20,1), (14,-1)]
def brootf11 : Lin := [(1,1), (13,1), (4,-1)]
def brootf12 : Lin := [(6,1), (13,1), (9,-1)]
def brootf13 : Lin := [(0,1), (7,1), (2,-1)]
def brootf14 : Lin := [(0,1), (10,1), (5,-1)]
def brootf15 : Lin := [(1,1), (11,1), (2,-1)]
def brootf16 : Lin := [(11,1), (13,1), (16,-1)]
def brootf17 : Lin := [(11,1), (14,1), (17,-1)]
def brootf18 : Lin := [(8,1), (18,1), (9,-1)]
def brootf19 : Lin := [(8,1), (10,1), (19,-1)]
def brootf20 : Lin := [(18,1), (20,1), (19,-1)]
def brootf21 : Lin := [(15,1), (18,1), (16,-1)]
def brootf22 : Lin := [(4,1), (18,1), (3,-1)]
def brootf23 : Lin := [(3,1), (18,1), (4,-1)]
def brootf24 : Lin := [(21,1), (14,-1)]
def brootf25 : Lin := [(21,100), (12,-36), (14,-48), (19,-48)]
def brootf26 : Lin := [(13,1), (16,1), (11,-1)]
def brootf27 : Lin := [(21,100), (8,-36), (9,-48), (18,-48)]
def brootf28 : Lin := [(5,1), (10,1), (0,-1)]
def brootf29 : Lin := [(21,1), (9,-1)]
def brootf30 : Lin := [(11,1), (15,1), (12,-1)]
def brootf31 : Lin := [(1,1), (3,1), (12,-1)]
def brootf32 : Lin := [(7,1), (10,1), (17,-1)]
def brootf33 : Lin := [(7,1), (15,1), (8,-1)]
def brootf34 : Lin := [(3,1), (15,1), (2,-1)]
def brootf35 : Lin := [(9,1), (10,1), (20,-1)]
def brootf36 : Lin := [(6,1), (10,1), (14,-1)]
def brootf37 : Lin := [(1,1), (5,1), (14,-1)]
def brootf38 : Lin := [(13,1), (14,1), (20,-1)]
def brootf39 : Lin := [(1,1), (14,1), (5,-1)]
def brootf40 : Lin := [(0,1), (9,1), (4,-1)]
def brootf41 : Lin := [(3,1), (5,1), (19,-1)]
def brootf42 : Lin := [(6,1), (7,1), (11,-1)]
def brootf43 : Lin := [(4,1), (13,1), (1,-1)]
def brootf44 : Lin := [(21,100), (2,-12), (4,-36), (5,-36), (16,-12), (17,-12), (20,-36)]
def brootf45 : Lin := [(8,1), (15,1), (7,-1)]
def brootf46 : Lin := [(0,1), (3,1), (8,-1)]
def brootf47 : Lin := [(10,1), (14,1), (6,-1)]
def brootf48 : Lin := [(8,1), (12,1), (6,-1)]
def brootf49 : Lin := [(1,1), (4,1), (13,-1)]
def brootf50 : Lin := [(2,1), (17,1), (5,-1)]
def brootf51 : Lin := [(15,1), (17,1), (19,-1)]
def brootf52 : Lin := [(1,1), (12,1), (3,-1)]
def brootf53 : Lin := [(2,1), (16,1), (4,-1)]
def brootf54 : Lin := [(6,1), (9,1), (13,-1)]
def brootf55 : Lin := [(14,1), (19,1), (12,-1)]
def brootf56 : Lin := [(14,1), (20,1), (13,-1)]
def brootf57 : Lin := [(10,1), (19,1), (8,-1)]
def brootf58 : Lin := [(9,1), (20,1), (10,-1)]
def brootf59 : Lin := [(7,1), (8,1), (15,-1)]
def brootf60 : Lin := [(3,1), (12,1), (1,-1)]
def brootf61 : Lin := [(21,1), (20,-1)]
def brootf62 : Lin := [(21,100), (6,-8), (8,-12), (9,-4), (10,-12), (12,-24), (13,-8), (14,-24), (18,-12), (19,-36), (20,-12)]
def brootf63 : Lin := [(21,100), (0,-8), (2,-16), (3,-8), (4,-16), (5,-16), (7,-8), (8,-4), (9,-8), (10,-8), (15,-8), (16,-16), (17,-16), (18,-8), (19,-8), (20,-16)]
def brootf64 : Lin := [(2,1), (15,1), (3,-1)]
def brootf65 : Lin := [(7,1), (11,1), (6,-1)]
def brootf66 : Lin := [(21,1), (6,-1)]
def brootf67 : Lin := [(4,1), (5,-1)]
def brootf68 : Lin := [(16,1), (5,-1)]
def brootf69 : Lin := [(1,1), (6,1), (0,-1)]
def brootf70 : Lin := [(19,1), (20,1), (18,-1)]
def brootf71 : Lin := [(6,1), (11,1), (7,-1)]
def brootf72 : Lin := [(3,1), (8,1), (0,-1)]
def brootf73 : Lin := [(21,81), (3,-24), (4,-32), (18,-48)]
def brootf74 : Lin := [(21,100), (1,-8), (2,-4), (3,-8), (4,-4), (5,-12), (11,-8), (12,-16), (13,-8), (14,-24), (15,-8), (16,-4), (17,-12), (18,-8), (19,-24), (20,-12)]
def brootf75 : Lin := [(21,81), (11,-24), (14,-48), (17,-32)]
def brootf76 : Lin := [(21,100), (1,-8), (2,-4), (3,-8), (4,-8), (5,-8), (11,-8), (12,-16), (13,-16), (14,-16), (15,-8), (16,-8), (17,-8), (18,-16), (19,-16), (20,-16)]
def brootf77 : Lin := [(10,1)]
def brootf78 : Lin := [(21,81), (12,-24), (13,-12), (14,-36), (18,-8), (19,-24), (20,-12)]
def brootf79 : Lin := [(21,100), (0,-8), (2,-4), (3,-8), (4,-12), (5,-4), (7,-8), (8,-16), (9,-24), (10,-8), (15,-8), (16,-12), (17,-4), (18,-24), (19,-8), (20,-12)]
def brootf80 : Lin := [(0,1), (8,1), (3,-1)]
def brootf81 : Lin := [(11,1), (16,1), (13,-1)]
def brootf82 : Lin := [(9,1), (13,1), (6,-1)]
def brootf83 : Lin := [(6,1), (12,1), (8,-1)]
def brootf84 : Lin := [(21,100), (0,-4), (1,-4), (2,-4), (3,-8), (4,-8), (5,-8), (6,-4), (7,-4), (8,-8), (9,-8), (10,-8), (11,-4), (12,-8), (13,-8), (14,-8), (15,-8), (16,-8), (17,-8), (18,-16), (19,-16), (20,-16)]
def brootf85 : Lin := [(21,1)]
def brootf86 : Lin := [(7,1), (9,1), (16,-1)]
def brootf87 : Lin := [(7,1), (17,1), (10,-1)]
def brootf88 : Lin := [(18,1), (19,1), (20,-1)]
def brootf89 : Lin := [(21,100), (2,-36), (4,-12), (5,-36), (16,-12), (17,-36), (20,-12)]
def brootf90 : Lin := [(7,1)]
def brootf91 : Lin := [(8,1)]
def brootf92 : Lin := [(12,1)]
def brootf93 : Lin := [(14,1)]
def brootf94 : Lin := [(19,1)]
def brootf95 : Lin := [(11,1), (12,1), (15,-1)]
def brootf96 : Lin := [(0,1), (4,1), (9,-1)]
def brootf97 : Lin := [(2,1), (3,1), (15,-1)]
def brootf98 : Lin := [(16,1), (20,1), (17,-1)]
def brootf99 : Lin := [(0,1), (5,1), (10,-1)]
def brootf100 : Lin := [(21,100), (18,-32), (19,-32), (20,-64)]
def brootf101 : Lin := [(21,100), (16,-48), (17,-48), (20,-36)]
def brootf102 : Lin := [(0,1)]
def brootf103 : Lin := [(21,100), (1,-8), (2,-12), (4,-4), (5,-12), (11,-24), (13,-8), (14,-24), (16,-12), (17,-36), (20,-12)]
def brootf104 : Lin := [(3,1)]
def brootf105 : Lin := [(21,1), (5,-1)]
def brootf106 : Lin := [(17,1), (5,-1)]
def brootf107 : Lin := [(21,1), (17,-1)]
def brootf108 : Lin := [(2,1), (4,1), (16,-1)]
def brootf109 : Lin := [(21,1), (11,-1)]
def brootf110 : Lin := [(21,1), (10,-1)]
def brootf111 : Lin := [(21,100), (0,-8), (2,-12), (4,-12), (5,-4), (7,-24), (9,-24), (10,-8), (16,-36), (17,-12), (20,-12)]
def brootf112 : Lin := [(2,1), (5,1), (17,-1)]
def brootf113 : Lin := [(3,1), (4,1), (18,-1)]
def brootf114 : Lin := [(21,100), (1,-8), (2,-8), (3,-4), (4,-4), (5,-12), (11,-16), (12,-8), (13,-8), (14,-24), (15,-8), (16,-8), (17,-24), (18,-4), (19,-12), (20,-12)]
def brootf115 : Lin := [(21,100), (4,-48), (5,-36), (20,-48)]
def brootf116 : Lin := [(21,100), (6,-8), (8,-12), (9,-8), (10,-8), (12,-24), (13,-16), (14,-16), (18,-24), (19,-24), (20,-16)]
def brootf117 : Lin := [(21,100), (15,-8), (16,-24), (17,-32), (18,-12), (19,-16), (20,-48)]
def brootf118 : Lin := [(21,100), (0,-8), (3,-12), (4,-16), (8,-24), (9,-32), (18,-48)]
def brootf119 : Lin := [(21,100), (0,-24), (2,-12), (4,-36), (5,-12), (7,-8), (9,-24), (10,-8), (16,-12), (17,-4), (20,-12)]
def brootf120 : Lin := [(21,100), (0,-16), (2,-8), (3,-8), (4,-24), (5,-8), (7,-8), (8,-8), (9,-24), (10,-8), (15,-4), (16,-12), (17,-4), (18,-12), (19,-4), (20,-12)]
def brootf121 : Lin := [(15,1), (16,1), (18,-1)]
def brootf122 : Lin := [(3,1), (19,1), (5,-1)]
def brootf123 : Lin := [(21,100), (1,-8), (2,-4), (3,-8), (5,-16), (11,-8), (12,-16), (14,-32), (15,-8), (17,-16), (19,-32)]
def brootf124 : Lin := [(21,100), (2,-36), (4,-48), (16,-48)]
def brootf125 : Lin := [(21,81), (6,-12), (7,-24), (9,-24), (10,-12), (11,-8), (13,-8), (14,-4), (16,-16), (17,-8), (20,-8)]
def brootf126 : Lin := [(21,100), (0,-8), (2,-16), (3,-8), (4,-24), (5,-8), (7,-8), (8,-4), (9,-12), (10,-4), (15,-8), (16,-24), (17,-8), (18,-12), (19,-4), (20,-12)]
def brootf127 : Lin := [(5,1), (20,1), (4,-1)]
def brootf128 : Lin := [(10,1), (17,1), (7,-1)]
def brootf129 : Lin := [(21,100), (2,-36), (4,-24), (5,-24), (16,-24), (17,-24), (20,-16)]
def brootf130 : Lin := [(1,1)]
def brootf131 : Lin := [(13,1)]
def brootf132 : Lin := [(21,100), (0,-12), (1,-12), (2,-12), (4,-24), (5,-24), (6,-4), (7,-4), (9,-8), (10,-8), (11,-4), (13,-8), (14,-8), (16,-8), (17,-8), (20,-16)]
def brootf133 : Lin := [(15,1)]
def brootf134 : Lin := [(18,1)]
def brootf135 : Lin := [(21,1), (4,-1)]
def brootf136 : Lin := [(21,1), (12,-1)]
def brootf137 : Lin := [(21,100), (0,-4), (1,-4), (2,-8), (3,-4), (4,-8), (5,-8), (6,-4), (7,-8), (8,-4), (9,-8), (10,-8), (11,-8), (12,-4), (13,-8), (14,-8), (15,-8), (16,-16), (17,-16), (18,-8), (19,-8), (20,-16)]
def brootf138 : Lin := [(21,100), (8,-16), (9,-32), (10,-16), (18,-32), (19,-16), (20,-32)]
def brootf139 : Lin := [(21,100), (1,-8), (2,-16), (3,-8), (4,-24), (5,-8), (11,-8), (12,-4), (13,-12), (14,-4), (15,-8), (16,-24), (17,-8), (18,-12), (19,-4), (20,-12)]
def brootf140 : Lin := [(21,100), (0,-4), (2,-4), (3,-8), (4,-12), (5,-8), (7,-4), (8,-8), (9,-12), (10,-8), (15,-8), (16,-12), (17,-8), (18,-24), (19,-16), (20,-24)]
def brootf141 : Lin := [(21,100), (6,-4), (7,-4), (8,-12), (9,-12), (10,-4), (11,-4), (12,-12), (13,-12), (14,-4), (15,-12), (16,-12), (17,-4), (18,-36), (19,-12), (20,-12)]
def brootf142 : Lin := [(21,100), (3,-16), (4,-64), (5,-16), (18,-16), (19,-4), (20,-16)]
def brootf143 : Lin := [(21,81), (0,-4), (1,-8), (2,-4), (4,-8), (5,-8), (6,-8), (7,-4), (9,-8), (10,-8), (11,-8), (13,-16), (14,-16), (16,-8), (17,-8), (20,-16)]
def brootn : ℕ := 1726292239457042117541508403532019376833415682316175348253972
def brootrows : List Row := [
  .p 1485451377941281691418036070103830574284733075606199698822496 0 15 3 7 2 8,
  .p 1183712270122691265993712068500900724354782282017219874180736 0 19 3 10 5 8,
  .p 158589699236973696299593901600429248054124487235210759777536 0 20 4 10 5 9,
  .p 1498015803382847716154016678332996350338885729392765915682432 1 15 3 11 2 12,
  .p 1180415527855382461413651255793514904769610376187551072347520 1 18 3 13 4 12,
  .p 217624480403942400766881240857591131117005738517385367484800 1 20 5 13 4 14,
  .p 1615032895895912800828528466310028072756184982235140573739584 6 20 10 13 9 14,
  .p 1007417939972334054017569264591591911653389383098638037062848 7 19 10 15 8 17,
  .p 231091401672952079726039901756516080849460837535999235231616 7 20 10 16 9 17,
  .p 841166635343578995248697514881835602472902173959092126175296 11 18 13 15 12 16,
  .m 70948637866018697204220406971956897580041436321442125001024 brootf0 brootf0,
  .m 81898606275291338877857868704055208995344370384426634436640 brootf0 brootf1,
  .m 8020634395104701534277576647551209639435806184178226470176 brootf0 brootf2,
  .m 82656569668752359694817221766227802284729801829460119823232 brootf0 brootf3,
  .m 77776938208179406992617838128717866238541678478568895590592 brootf0 brootf4,
  .m 103561070848101018073871376574883964863774176723344432316896 brootf0 brootf5,
  .m 213784262641310308143335592802105639334003791550473672460640 brootf0 brootf6,
  .m 73506573857683539538646981440765954257381883284954128125824 brootf0 brootf7,
  .m 64470435618694881328601866002660835060405067533723979214528 brootf0 brootf8,
  .m 141190351614163784766201631532166028938319256083202124955776 brootf0 brootf9,
  .m 151180196524027860411145767730899884300154329709284339841216 brootf5 brootf10,
  .m 121302186738347286776407202765714154447413579793235799667600 brootf11 brootf12,
  .m 29372513753399188067076593354437337847030719743315113393408 brootf12 brootf12,
  .m 294637168945939214763146643394400122424952532314269685591936 brootf13 brootf14,
  .m 37876464870291026951284981031062109993986507612655853010176 brootf15 brootf16,
  .m 175951306179589446551563780304922836831452325522640324177216 brootf14 brootf17,
  .m 86473313077877989348654475647947646013552496794208340589088 brootf12 brootf18,
  .m 57621515846667416646753715009778414905201152085092907725504 brootf15 brootf9,
  .m 63667678540623230235289821213409336996420379021418060304560 brootf13 brootf19,
  .m 145788646478529025364800448123377204257590478837724489439808 brootf16 brootf20,
  .m 41779587495526715617538326443853604602364999582676738006336 brootf12 brootf21,
  .m 16514142408543285059912512280984439037999184548594635254016 brootf22 brootf10,
  .m 120770825246232794269660897569341609536716079773431052798336 brootf23 brootf10,
  .m 349064761922005934268704040974802953232679339601235568307136 brootf14 brootf6,
  .m 43767208620142929020328724645195745506247952599793867803136 brootf16 brootf21,
  .m 49920936569243441616441887582451912878003403848023718247840 brootf24 brootf12,
  .m 1398423527178138823123469963151136903971692866170110874528 brootf25 brootf26,
  .m 5041390005006367855836946296663975336191687587473846692016 brootf27 brootf28,
  .m 76770425992090979709768591410614623116341584199308411081984 brootf29 brootf6,
  .m 208874605115207560645207754959546805851539199873205353250784 brootf30 brootf28,
  .m 353255551992139759841456411999897580702949198533771803268864 brootf31 brootf14,
  .m 129785071344804678136973669180567140782509397821199133492992 brootf32 brootf15,
  .m 42309552346678701423019789072536424787607739984084229840640 brootf33 brootf34,
  .m 172819612288439891227961365900768498040536134194577612968448 brootf31 brootf35,
  .m 14246774709201731867275282460014935277481100808637775799200 brootf13 brootf36,
  .m 12458162326651946913010319821140204407501906426748200630688 brootf37 brootf36,
  .m 17993746593269998688089240555117997708078512338114962370624 brootf38 brootf30,
  .m 82027264818309530763888479682355194681085871654273504275968 brootf39 brootf16,
  .m 71611195708871519765962336208260226967775208222246840941248 brootf40 brootf32,
  .m 9316419632144322620538343990627715039935142140712070882864 brootf41 brootf34,
  .m 192969242166330643286806084937617317049506281695074587328 brootf42 brootf9,
  .m 287533330666379028258405664278994629224220616635509829971616 brootf33 brootf43,
  .m 8189962052424923800939685668953434674533041064833570446360 brootf44 brootf0,
  .m 4356007367013486728183920518256009464391903903512055449216 brootf31 brootf45,
  .m 46673636296668568715490176936907825075873653586160221678960 brootf46 brootf45,
  .m 657864937400612822999633042582316156003357802801229839200 brootf10 brootf47,
  .m 57627006074629807861266086168187587664022630204398050223744 brootf48 brootf10,
  .m 10582215368286420665206064744182206785596723577756257382544 brootf49 brootf12,
  .m 14871205857593596922096240789249306439370590779997768249600 brootf50 brootf34,
  .m 18252166492250513896730156200697054150938993953812790148224 brootf51 brootf23,
  .m 227317003947036105270545179284385632102664000821105003110592 brootf32 brootf52,
  .m 102029597014218915717406718939252372638613934023524279473696 brootf32 brootf20,
  .m 59105330996605074313566632998705095883037981100194785073424 brootf53 brootf34,
  .m 212936590915789383099192335178035717988944756941474032905280 brootf14 brootf10,
  .m 56992187269358498074150398239606030011039980825735481501248 brootf54 brootf16,
  .m 70321762083122708577364265057791989789516804834117102158976 brootf34 brootf55,
  .m 58496249839408822898166062004129833802620642687160662372352 brootf32 brootf21,
  .m 325595413269790334711190301930508152213852584512668418908272 brootf34 brootf56,
  .m 11537634206249330617968228380184027816037809291414865655616 brootf34 brootf57,
  .m 44096681758504133289142859999981927614142166041553976256352 brootf32 brootf58,
  .m 287270163087884912669914784780955560063661316624747788205248 brootf59 brootf11,
  .m 26516274470277486070798267483686984299533574470922627738112 brootf60 brootf21,
  .m 38360937731262742963144682130178749103801957592601368544576 brootf42 brootf11,
  .m 396764025444409339609884290338004027591973630011229732619992 brootf61 brootf36,
  .m 18584359499926932580867088359147298229632259557301233331360 brootf62 brootf9,
  .m 23522593137366983125327031481261691381883227247771970572976 brootf63 brootf38,
  .m 121811656261746199581010256051571658502301545602826487381984 brootf13 brootf5,
  .m 310826059311007207923516046823474114528452906278813781256640 brootf46 brootf11,
  .m 206103676056056624987261213079888250671174011305573250560320 brootf32 brootf64,
  .m 27831313325491350292474376838715245595723185661834367525184 brootf12 brootf65,
  .m 1541200427907837774602216515722092251307534081480745868224 brootf36 brootf66,
  .m 283465371411680026080129476836363110178084521060389657338464 brootf9 brootf67,
  .m 66984761011385332784085798810514322075780708305651978769088 brootf12 brootf68,
  .m 39095003438439941550597220014220555539103066428320873436000 brootf12 brootf26,
  .m 36514265502434644810523667752121225086699148870847261134768 brootf69 brootf34,
  .m 37908131727541254653397342370632187310955752274113536040400 brootf34 brootf70,
  .m 139534900591443487059459669304916613552347238521580317148192 brootf71 brootf34,
  .m 154265550699601814179212753875505630425358214133645689488 brootf33 brootf72,
  .m 2887271050447355688068681606620012826776262370717125625432 brootf73 brootf36,
  .m 275383935277308611193535618719693084091687164583018664477568 brootf61 brootf12,
  .m 4467248046040401389000542925156495854827023855377176502728 brootf74 brootf64,
  .m 5377421643673293209035450055910904738621890218081549122824 brootf75 brootf6,
  .m 47649223060000739317516516277317608034804599013643977207536 brootf76 brootf77,
  .m 546490208341322543285727886263919927282208971631357240808 brootf78 brootf79,
  .m 508187977337701796983137104375601520189275498066547863492384 brootf80 brootf16,
  .m 174842411623514886568360999741514119965384103800356530978752 brootf10 brootf68,
  .m 27464866357222995627316418460651297311886676806497196313056 brootf46 brootf26,
  .m 195095038262775208238254301809160942446498044658661498017056 brootf16 brootf64,
  .m 42743037173953036111908668231639435237669658903477039224160 brootf11 brootf81,
  .m 238023118340097099755385000525923408472382101145984797784416 brootf46 brootf38,
  .m 90301512399667088978145783558740921851193514725220668940192 brootf30 brootf82,
  .m 36280091105217410283525093510952379906890109342323511040 brootf36 brootf39,
  .m 128474855010826560602613261587498618535138006760173732432048 brootf19 brootf33,
  .m 312278777816293065781477119556376216926319537294079805856064 brootf14 brootf83,
  .m 172328889405345687852023497605262105284311553684856227551520 brootf0 brootf16,
  .m 78436421731417620257049075380950937167748408310762414485184 brootf80 brootf32,
  .m 90574212798398271772529428033420292537789111484441588634800 brootf84 brootf85,
  .m 22330600127320575403412391713492773540545966528006462405840 brootf84 brootf86,
  .m 2960967279421613603824562965618325038399008257043621130608 brootf74 brootf87,
  .m 14208741429956560616461117655666396764349536466351491328256 brootf74 brootf88,
  .m 134126066857524760344477709580273285774586089188026856992 brootf89 brootf82,
  .m 26435209553255155966500239104311509139691922600737397631360 brootf84 brootf90,
  .m 34041625828333034635398129736889972567836712828230019586288 brootf84 brootf91,
  .m 13669632925134344135746370389672160117941286044175453760576 brootf84 brootf92,
  .m 62084870580670878860984434634451874005727040279345744829360 brootf84 brootf93,
  .m 37716151161840795376628940570522377996531823471611658383952 brootf84 brootf94,
  .m 2296546482173316166042954511856717208565460527953605967104 brootf72 brootf21,
  .m 374111763241509282181092439557980192966816950788438432546432 brootf57 brootf67,
  .m 53153281289334825065393801932627108280600486062623641167776 brootf32 brootf83,
  .m 1481497954381431755998823507760128465616252189845065445856 brootf12 brootf87,
  .m 64258234070581195644960230823702919657368899548094727788400 brootf46 brootf19,
  .m 44573015243257182162118228494640201783533414665971693349760 brootf42 brootf16,
  .m 38036254527184309131380942159322162309746771839728750739872 brootf11 brootf87,
  .m 38498992586814962317322647924850629052611173332043873950304 brootf46 brootf47,
  .m 140776368149506099246261804331363077898524498339757283185856 brootf31 brootf11,
  .m 63834480873559059235373584560834120649323977834147548330464 brootf36 brootf4,
  .m 69397688997685633554194314704499311395968098849884192204016 brootf0 brootf34,
  .m 60570626390892269677993825062679847666183527200185291823648 brootf14 brootf95,
  .m 103219715592920969493342021898427833429224604732715388057984 brootf32 brootf33,
  .m 103154449379307777314689722450240550032929812625042725427328 brootf96 brootf36,
  .m 14315263519760211349282919508974940558956377488309449455776 brootf30 brootf43,
  .m 44167103071453023593095084105180458573971631137161855991712 brootf97 brootf14,
  .m 245296353422417073368738330862747317555857185555368046665664 brootf6 brootf66,
  .m 46994681451442745340716441631395211319844813782738583783232 brootf32 brootf4,
  .m 229048671821548890084428819051141211010645906379351511076992 brootf98 brootf57,
  .m 16057755041559837642201925417666880020842777011184136770912 brootf11 brootf67,
  .m 256053676174431645698050589455889366071741320246996139091088 brootf99 brootf34,
  .m 257785500407139168375415410267361411777233673618268253958464 brootf14 brootf23,
  .m 13323182121413946913661645450078624056012631074566344594976 brootf54 brootf32,
  .m 334280621978683986115456402046141906151230964815821156479264 brootf11 brootf70,
  .m 53813236552977613920580944321946936862210550906436227628800 brootf14 brootf67,
  .m 3234058699820799287714075886074859467391849018261249648915 brootf100 brootf0,
  .m 2185163759348006736127292173797242434312601440874998947162 brootf101 brootf36,
  .m 89771832664508261234594148733501158233927765891666464947792 brootf84 brootf102,
  .m 17185138771265820138301926243996923399120977742083758713304 brootf103 brootf104,
  .m 100471449469351921109083587434943114871825144577543715425904 brootf84 brootf105,
  .m 110334648708890560985552971960366092017136550747536668172672 brootf1 brootf34,
  .m 67421273717576510925958604058578087998277256524299413457248 brootf0 brootf14,
  .m 159822138988232882685621050014449160418450197644307710828288 brootf0 brootf32,
  .m 104600811692934635429689804587085111963355784108306956635104 brootf38 brootf33,
  .m 138956777521161375028969883904947625643192626741272781111744 brootf16 brootf70,
  .m 55553942932450097567948473639906933485968836692389366518368 brootf0 brootf36,
  .m 51490749340765446961537250480282580461538375427235070391680 brootf36 brootf106,
  .m 49794478628153913593077483102449579757766445048389290633536 brootf10 brootf107,
  .m 219556895488857004665665886162776294427765569178065842458768 brootf108 brootf34,
  .m 94796078657980754475549592011978682217523694142059013430528 brootf0 brootf109,
  .m 362244010718300738806510948539939079731857580582482001357504 brootf34 brootf110,
  .m 65079468735210321627777342804992343899999322529672170102912 brootf0 brootf46,
  .m 14640108497804275911573684336224691161740764318314852369616 brootf84 brootf3,
  .m 690592604757677132568694613275195092137393361851779108320 brootf74 brootf99,
  .m 3801127092072480319428427249918376288031501085627087218360 brootf111 brootf31,
  .m 8665134841633086600188808251554327977789571330569473541600 brootf111 brootf97,
  .m 5299306006679915356062737391858611174487274804774057062936 brootf79 brootf112,
  .m 1477091177465004935555828361095309752989735409034845696368 brootf111 brootf113,
  .m 11344086098869809683352857197730224860603745595862100236000 brootf114 brootf41,
  .m 1116042185708035023551874123523147796068575923579806823688 brootf74 brootf80,
  .m 2547099159066790927228620780482332473437437861474897934448 brootf115 brootf36,
  .m 10401386990765145840002442695292741855007545097561005672072 brootf116 brootf19,
  .m 6248417611238401106811356513035058206467457581471287545584 brootf117 brootf12,
  .m 7762756480146747683924380765721698081287668974648393259520 brootf118 brootf16,
  .m 2338292823534585338179412948412091429449570098770167117852 brootf119 brootf64,
  .m 4093704027461790557976028683553337326238706027353956111296 brootf120 brootf121,
  .m 2883414510890372717869782663817944225860541005973587149344 brootf103 brootf23,
  .m 7623205626408578613745986502647751209730998289609961258352 brootf111 brootf122,
  .m 11300595679526498243644524219340524755433822893963722283160 brootf74 brootf18,
  .m 20301111259441866774327741522294994415948460794440937455008 brootf79 brootf2,
  .m 4922272281111489937167942996003521169786823020198852028920 brootf123 brootf43,
  .m 3308344416407816992318981967140290549819355430526104517168 brootf63 brootf82,
  .m 9177520825886363667446050071488924852208593879253482467584 brootf124 brootf5,
  .m 9275234633929259169210700876332601832516416364221241327712 brootf125 brootf10,
  .m 15376324462913866727690586110562909394715198565706947959712 brootf126 brootf28,
  .m 18448359729077345783929878348660813795571327763636775835584 brootf84 brootf127,
  .m 4160386142270606542501720503486316580595486813625080326544 brootf126 brootf128,
  .m 19905843633613245280231719737540621062291750433063447173584 brootf129 brootf57,
  .m 51712258605165729812206456029152050745803736424157453518192 brootf84 brootf130,
  .m 17479573247291469274761725682162346582146976498392177282336 brootf126 brootf77,
  .m 43151896078841658786764583791426381454677192116484935182336 brootf63 brootf131,
  .m 55122306414599855020482020219069368356281545458233698871184 brootf132 brootf133,
  .m 24260528047969836139785852280475266104843063609180452215776 brootf84 brootf134,
  .m 15080059270335391923682012225701397052237790486957526630368 brootf84 brootf135,
  .m 46215114461928457481437851772586678390193782550168564307632 brootf84 brootf107,
  .m 90915056217992899648903520238108950101913449232579421840576 brootf32 brootf10,
  .m 55590333305266002140217870908635977233772332511018749680416 brootf9 brootf98,
  .m 22989714997358161278118558759537436599692542690536681418544 brootf31 brootf34,
  .m 47746465088001439292673278208986526960787511472290560719312 brootf12 brootf64,
  .m 8696070622261082728109429559889527328713822563544414206880 brootf12 brootf53,
  .m 83569517449872104883829536609215071664485332279981762564096 brootf34 brootf136,
  .m 10958930916436764649712537774227483219122630883956652037184 brootf30 brootf57,
  .m 906207696698766374645525290925115099643361414217125438520 brootf79 brootf37,
  .m 1225406016436458990111083632866111419495409371043625828296 brootf137 brootf97,
  .m 3648843635703452027959441596053940938813121411151635106722 brootf138 brootf36,
  .m 7681959649096525386620129451754399936546927480144842892224 brootf139 brootf19,
  .m 3541885905400782408784902005985594046215561797276456781888 brootf140 brootf15,
  .m 646308964313898996111611563833754966850493749583962579808 brootf141 brootf11,
  .m 961240403223562076201631109547581111074671778477171673224 brootf142 brootf12,
  .m 6673622005566225126305118954304238931598965798820428663888 brootf137 brootf60,
  .m 1913793832027703954046805586346218190954527836233820336536 brootf143 brootf6,
  .m 837068796620769401354155932947261473693363381664480042448 brootf74 brootf109]
theorem brootcert : checkCert s brootn brootrows = true := by decide +kernel
theorem brootproof {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α) (ha0 : ρ v0 v6 ≤ ρ v0 v5) (ha1 : ρ v0 v6 ≤ ρ v3 v5) (ha2 : ρ v0 v6 ≤ ρ v3 v6)  (hs : 0 < ev (coords ρ z v0 v1 v2 v3 v4 v5 v6) s) : False := by
  let x := coords ρ z v0 v1 v2 v3 v4 v5 v6
  have hbrootf0 : 0 ≤ ev x brootf0 := by exact hs.le
  have hbrootf1 : 0 ≤ ev x brootf1 := by apply tri x 1 2 11; have h := H.triangle v0 v2 v3; exact h
  have hbrootf2 : 0 ≤ ev x brootf2 := by apply tri x 12 19 14; have h := H.triangle v4 v2 v6; rw [H.symm v4 v2] at h; exact h
  have hbrootf3 : 0 ≤ ev x brootf3 := by apply tri x 0 2 7; have h := H.triangle v0 v1 v3; exact h
  have hbrootf4 : 0 ≤ ev x brootf4 := by apply tri x 15 19 17; have h := H.triangle v4 v3 v6; rw [H.symm v4 v3] at h; exact h
  have hbrootf5 : 0 ≤ ev x brootf5 := by apply tri x 13 18 12; have h := H.triangle v5 v2 v4; rw [H.symm v5 v2, H.symm v5 v4] at h; exact h
  have hbrootf6 : 0 ≤ ev x brootf6 := by apply tri x 10 20 9; have h := H.triangle v6 v1 v5; rw [H.symm v6 v1, H.symm v6 v5] at h; exact h
  have hbrootf7 : 0 ≤ ev x brootf7 := by apply tri x 0 1 6; have h := H.triangle v0 v1 v2; exact h
  have hbrootf8 : 0 ≤ ev x brootf8 := by apply tri x 6 8 12; have h := H.triangle v1 v2 v4; exact h
  have hbrootf9 : 0 ≤ ev x brootf9 := by apply tri x 12 13 18; have h := H.triangle v2 v4 v5; exact h
  have hbrootf10 : 0 ≤ ev x brootf10 := by apply tri x 13 20 14; have h := H.triangle v5 v2 v6; rw [H.symm v5 v2] at h; exact h
  have hbrootf11 : 0 ≤ ev x brootf11 := by apply tri x 1 13 4; have h := H.triangle v2 v0 v5; rw [H.symm v2 v0] at h; exact h
  have hbrootf12 : 0 ≤ ev x brootf12 := by apply tri x 6 13 9; have h := H.triangle v2 v1 v5; rw [H.symm v2 v1] at h; exact h
  have hbrootf13 : 0 ≤ ev x brootf13 := by apply tri x 0 7 2; have h := H.triangle v1 v0 v3; rw [H.symm v1 v0] at h; exact h
  have hbrootf14 : 0 ≤ ev x brootf14 := by apply tri x 0 10 5; have h := H.triangle v1 v0 v6; rw [H.symm v1 v0] at h; exact h
  have hbrootf15 : 0 ≤ ev x brootf15 := by apply tri x 1 11 2; have h := H.triangle v2 v0 v3; rw [H.symm v2 v0] at h; exact h
  have hbrootf16 : 0 ≤ ev x brootf16 := by apply tri x 11 13 16; have h := H.triangle v2 v3 v5; exact h
  have hbrootf17 : 0 ≤ ev x brootf17 := by apply tri x 11 14 17; have h := H.triangle v2 v3 v6; exact h
  have hbrootf18 : 0 ≤ ev x brootf18 := by apply tri x 8 18 9; have h := H.triangle v4 v1 v5; rw [H.symm v4 v1] at h; exact h
  have hbrootf19 : 0 ≤ ev x brootf19 := by apply tri x 8 10 19; have h := H.triangle v1 v4 v6; exact h
  have hbrootf20 : 0 ≤ ev x brootf20 := by apply tri x 18 20 19; have h := H.triangle v5 v4 v6; rw [H.symm v5 v4] at h; exact h
  have hbrootf21 : 0 ≤ ev x brootf21 := by apply tri x 15 18 16; have h := H.triangle v4 v3 v5; rw [H.symm v4 v3] at h; exact h
  have hbrootf22 : 0 ≤ ev x brootf22 := by apply tri x 4 18 3; have h := H.triangle v5 v0 v4; rw [H.symm v5 v0, H.symm v5 v4] at h; exact h
  have hbrootf23 : 0 ≤ ev x brootf23 := by apply tri x 3 18 4; have h := H.triangle v4 v0 v5; rw [H.symm v4 v0] at h; exact h
  have hbrootf24 : 0 ≤ ev x brootf24 := by exact diff x 21 14 (H.diam v2 v6)
  have hbrootf25 : 0 ≤ ev x brootf25 := by exact (trim_ok x (fullMass 0 0 3 0 3 0 4)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 3 0 3 0 4
  have hbrootf26 : 0 ≤ ev x brootf26 := by apply tri x 13 16 11; have h := H.triangle v5 v2 v3; rw [H.symm v5 v2, H.symm v5 v3] at h; exact h
  have hbrootf27 : 0 ≤ ev x brootf27 := by exact (trim_ok x (fullMass 0 3 0 0 3 4 0)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 3 0 0 3 4 0
  have hbrootf28 : 0 ≤ ev x brootf28 := by apply tri x 5 10 0; have h := H.triangle v6 v0 v1; rw [H.symm v6 v0, H.symm v6 v1] at h; exact h
  have hbrootf29 : 0 ≤ ev x brootf29 := by exact diff x 21 9 (H.diam v1 v5)
  have hbrootf30 : 0 ≤ ev x brootf30 := by apply tri x 11 15 12; have h := H.triangle v3 v2 v4; rw [H.symm v3 v2] at h; exact h
  have hbrootf31 : 0 ≤ ev x brootf31 := by apply tri x 1 3 12; have h := H.triangle v0 v2 v4; exact h
  have hbrootf32 : 0 ≤ ev x brootf32 := by apply tri x 7 10 17; have h := H.triangle v1 v3 v6; exact h
  have hbrootf33 : 0 ≤ ev x brootf33 := by apply tri x 7 15 8; have h := H.triangle v3 v1 v4; rw [H.symm v3 v1] at h; exact h
  have hbrootf34 : 0 ≤ ev x brootf34 := by apply tri x 3 15 2; have h := H.triangle v4 v0 v3; rw [H.symm v4 v0, H.symm v4 v3] at h; exact h
  have hbrootf35 : 0 ≤ ev x brootf35 := by apply tri x 9 10 20; have h := H.triangle v1 v5 v6; exact h
  have hbrootf36 : 0 ≤ ev x brootf36 := by apply tri x 6 10 14; have h := H.triangle v1 v2 v6; exact h
  have hbrootf37 : 0 ≤ ev x brootf37 := by apply tri x 1 5 14; have h := H.triangle v0 v2 v6; exact h
  have hbrootf38 : 0 ≤ ev x brootf38 := by apply tri x 13 14 20; have h := H.triangle v2 v5 v6; exact h
  have hbrootf39 : 0 ≤ ev x brootf39 := by apply tri x 1 14 5; have h := H.triangle v2 v0 v6; rw [H.symm v2 v0] at h; exact h
  have hbrootf40 : 0 ≤ ev x brootf40 := by apply tri x 0 9 4; have h := H.triangle v1 v0 v5; rw [H.symm v1 v0] at h; exact h
  have hbrootf41 : 0 ≤ ev x brootf41 := by apply tri x 3 5 19; have h := H.triangle v0 v4 v6; exact h
  have hbrootf42 : 0 ≤ ev x brootf42 := by apply tri x 6 7 11; have h := H.triangle v1 v2 v3; exact h
  have hbrootf43 : 0 ≤ ev x brootf43 := by apply tri x 4 13 1; have h := H.triangle v5 v0 v2; rw [H.symm v5 v0, H.symm v5 v2] at h; exact h
  have hbrootf44 : 0 ≤ ev x brootf44 := by exact (trim_ok x (fullMass 3 0 0 1 0 3 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 0 0 1 0 3 3
  have hbrootf45 : 0 ≤ ev x brootf45 := by apply tri x 8 15 7; have h := H.triangle v4 v1 v3; rw [H.symm v4 v1, H.symm v4 v3] at h; exact h
  have hbrootf46 : 0 ≤ ev x brootf46 := by apply tri x 0 3 8; have h := H.triangle v0 v1 v4; exact h
  have hbrootf47 : 0 ≤ ev x brootf47 := by apply tri x 10 14 6; have h := H.triangle v6 v1 v2; rw [H.symm v6 v1, H.symm v6 v2] at h; exact h
  have hbrootf48 : 0 ≤ ev x brootf48 := by apply tri x 8 12 6; have h := H.triangle v4 v1 v2; rw [H.symm v4 v1, H.symm v4 v2] at h; exact h
  have hbrootf49 : 0 ≤ ev x brootf49 := by apply tri x 1 4 13; have h := H.triangle v0 v2 v5; exact h
  have hbrootf50 : 0 ≤ ev x brootf50 := by apply tri x 2 17 5; have h := H.triangle v3 v0 v6; rw [H.symm v3 v0] at h; exact h
  have hbrootf51 : 0 ≤ ev x brootf51 := by apply tri x 15 17 19; have h := H.triangle v3 v4 v6; exact h
  have hbrootf52 : 0 ≤ ev x brootf52 := by apply tri x 1 12 3; have h := H.triangle v2 v0 v4; rw [H.symm v2 v0] at h; exact h
  have hbrootf53 : 0 ≤ ev x brootf53 := by apply tri x 2 16 4; have h := H.triangle v3 v0 v5; rw [H.symm v3 v0] at h; exact h
  have hbrootf54 : 0 ≤ ev x brootf54 := by apply tri x 6 9 13; have h := H.triangle v1 v2 v5; exact h
  have hbrootf55 : 0 ≤ ev x brootf55 := by apply tri x 14 19 12; have h := H.triangle v6 v2 v4; rw [H.symm v6 v2, H.symm v6 v4] at h; exact h
  have hbrootf56 : 0 ≤ ev x brootf56 := by apply tri x 14 20 13; have h := H.triangle v6 v2 v5; rw [H.symm v6 v2, H.symm v6 v5] at h; exact h
  have hbrootf57 : 0 ≤ ev x brootf57 := by apply tri x 10 19 8; have h := H.triangle v6 v1 v4; rw [H.symm v6 v1, H.symm v6 v4] at h; exact h
  have hbrootf58 : 0 ≤ ev x brootf58 := by apply tri x 9 20 10; have h := H.triangle v5 v1 v6; rw [H.symm v5 v1] at h; exact h
  have hbrootf59 : 0 ≤ ev x brootf59 := by apply tri x 7 8 15; have h := H.triangle v1 v3 v4; exact h
  have hbrootf60 : 0 ≤ ev x brootf60 := by apply tri x 3 12 1; have h := H.triangle v4 v0 v2; rw [H.symm v4 v0, H.symm v4 v2] at h; exact h
  have hbrootf61 : 0 ≤ ev x brootf61 := by exact diff x 21 20 (H.diam v5 v6)
  have hbrootf62 : 0 ≤ ev x brootf62 := by exact (trim_ok x (fullMass 0 1 2 0 3 1 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 1 2 0 3 1 3
  have hbrootf63 : 0 ≤ ev x brootf63 := by exact (trim_ok x (fullMass 2 1 0 2 1 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 1 0 2 1 2 2
  have hbrootf64 : 0 ≤ ev x brootf64 := by apply tri x 2 15 3; have h := H.triangle v3 v0 v4; rw [H.symm v3 v0] at h; exact h
  have hbrootf65 : 0 ≤ ev x brootf65 := by apply tri x 7 11 6; have h := H.triangle v3 v1 v2; rw [H.symm v3 v1, H.symm v3 v2] at h; exact h
  have hbrootf66 : 0 ≤ ev x brootf66 := by exact diff x 21 6 (H.diam v1 v2)
  have hbrootf67 : 0 ≤ ev x brootf67 := by exact diff x 4 5 ha0
  have hbrootf68 : 0 ≤ ev x brootf68 := by exact diff x 16 5 ha1
  have hbrootf69 : 0 ≤ ev x brootf69 := by apply tri x 1 6 0; have h := H.triangle v2 v0 v1; rw [H.symm v2 v0, H.symm v2 v1] at h; exact h
  have hbrootf70 : 0 ≤ ev x brootf70 := by apply tri x 19 20 18; have h := H.triangle v6 v4 v5; rw [H.symm v6 v4, H.symm v6 v5] at h; exact h
  have hbrootf71 : 0 ≤ ev x brootf71 := by apply tri x 6 11 7; have h := H.triangle v2 v1 v3; rw [H.symm v2 v1] at h; exact h
  have hbrootf72 : 0 ≤ ev x brootf72 := by apply tri x 3 8 0; have h := H.triangle v4 v0 v1; rw [H.symm v4 v0, H.symm v4 v1] at h; exact h
  have hbrootf73 : 0 ≤ ev x brootf73 := by exact (trim_ok x (fullMass 2 0 0 0 3 4 0)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 0 0 0 3 4 0
  have hbrootf74 : 0 ≤ ev x brootf74 := by exact (trim_ok x (fullMass 1 0 2 1 2 1 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 0 2 1 2 1 3
  have hbrootf75 : 0 ≤ ev x brootf75 := by exact (trim_ok x (fullMass 0 0 3 2 0 0 4)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 3 2 0 0 4
  have hbrootf76 : 0 ≤ ev x brootf76 := by exact (trim_ok x (fullMass 1 0 2 1 2 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 0 2 1 2 2 2
  have hbrootf77 : 0 ≤ ev x brootf77 := by exact single x 10 (H.nn v1 v6)
  have hbrootf78 : 0 ≤ ev x brootf78 := by exact (trim_ok x (fullMass 0 0 3 0 2 1 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 3 0 2 1 3
  have hbrootf79 : 0 ≤ ev x brootf79 := by exact (trim_ok x (fullMass 1 2 0 1 2 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 2 0 1 2 3 1
  have hbrootf80 : 0 ≤ ev x brootf80 := by apply tri x 0 8 3; have h := H.triangle v1 v0 v4; rw [H.symm v1 v0] at h; exact h
  have hbrootf81 : 0 ≤ ev x brootf81 := by apply tri x 11 16 13; have h := H.triangle v3 v2 v5; rw [H.symm v3 v2] at h; exact h
  have hbrootf82 : 0 ≤ ev x brootf82 := by apply tri x 9 13 6; have h := H.triangle v5 v1 v2; rw [H.symm v5 v1, H.symm v5 v2] at h; exact h
  have hbrootf83 : 0 ≤ ev x brootf83 := by apply tri x 6 12 8; have h := H.triangle v2 v1 v4; rw [H.symm v2 v1] at h; exact h
  have hbrootf84 : 0 ≤ ev x brootf84 := by exact (trim_ok x (fullMass 1 1 1 1 2 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 1 1 1 2 2 2
  have hbrootf85 : 0 ≤ ev x brootf85 := by exact single x 21 hz.le
  have hbrootf86 : 0 ≤ ev x brootf86 := by apply tri x 7 9 16; have h := H.triangle v1 v3 v5; exact h
  have hbrootf87 : 0 ≤ ev x brootf87 := by apply tri x 7 17 10; have h := H.triangle v3 v1 v6; rw [H.symm v3 v1] at h; exact h
  have hbrootf88 : 0 ≤ ev x brootf88 := by apply tri x 18 19 20; have h := H.triangle v4 v5 v6; exact h
  have hbrootf89 : 0 ≤ ev x brootf89 := by exact (trim_ok x (fullMass 3 0 0 3 0 1 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 0 0 3 0 1 3
  have hbrootf90 : 0 ≤ ev x brootf90 := by exact single x 7 (H.nn v1 v3)
  have hbrootf91 : 0 ≤ ev x brootf91 := by exact single x 8 (H.nn v1 v4)
  have hbrootf92 : 0 ≤ ev x brootf92 := by exact single x 12 (H.nn v2 v4)
  have hbrootf93 : 0 ≤ ev x brootf93 := by exact single x 14 (H.nn v2 v6)
  have hbrootf94 : 0 ≤ ev x brootf94 := by exact single x 19 (H.nn v4 v6)
  have hbrootf95 : 0 ≤ ev x brootf95 := by apply tri x 11 12 15; have h := H.triangle v2 v3 v4; exact h
  have hbrootf96 : 0 ≤ ev x brootf96 := by apply tri x 0 4 9; have h := H.triangle v0 v1 v5; exact h
  have hbrootf97 : 0 ≤ ev x brootf97 := by apply tri x 2 3 15; have h := H.triangle v0 v3 v4; exact h
  have hbrootf98 : 0 ≤ ev x brootf98 := by apply tri x 16 20 17; have h := H.triangle v5 v3 v6; rw [H.symm v5 v3] at h; exact h
  have hbrootf99 : 0 ≤ ev x brootf99 := by apply tri x 0 5 10; have h := H.triangle v0 v1 v6; exact h
  have hbrootf100 : 0 ≤ ev x brootf100 := by exact (trim_ok x (fullMass 0 0 0 0 2 4 4)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 0 0 2 4 4
  have hbrootf101 : 0 ≤ ev x brootf101 := by exact (trim_ok x (fullMass 0 0 0 4 0 3 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 0 4 0 3 3
  have hbrootf102 : 0 ≤ ev x brootf102 := by exact single x 0 (H.nn v0 v1)
  have hbrootf103 : 0 ≤ ev x brootf103 := by exact (trim_ok x (fullMass 1 0 2 3 0 1 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 0 2 3 0 1 3
  have hbrootf104 : 0 ≤ ev x brootf104 := by exact single x 3 (H.nn v0 v4)
  have hbrootf105 : 0 ≤ ev x brootf105 := by exact diff x 21 5 (H.diam v0 v6)
  have hbrootf106 : 0 ≤ ev x brootf106 := by exact diff x 17 5 ha2
  have hbrootf107 : 0 ≤ ev x brootf107 := by exact diff x 21 17 (H.diam v3 v6)
  have hbrootf108 : 0 ≤ ev x brootf108 := by apply tri x 2 4 16; have h := H.triangle v0 v3 v5; exact h
  have hbrootf109 : 0 ≤ ev x brootf109 := by exact diff x 21 11 (H.diam v2 v3)
  have hbrootf110 : 0 ≤ ev x brootf110 := by exact diff x 21 10 (H.diam v1 v6)
  have hbrootf111 : 0 ≤ ev x brootf111 := by exact (trim_ok x (fullMass 1 2 0 3 0 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 2 0 3 0 3 1
  have hbrootf112 : 0 ≤ ev x brootf112 := by apply tri x 2 5 17; have h := H.triangle v0 v3 v6; exact h
  have hbrootf113 : 0 ≤ ev x brootf113 := by apply tri x 3 4 18; have h := H.triangle v0 v4 v5; exact h
  have hbrootf114 : 0 ≤ ev x brootf114 := by exact (trim_ok x (fullMass 1 0 2 2 1 1 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 0 2 2 1 1 3
  have hbrootf115 : 0 ≤ ev x brootf115 := by exact (trim_ok x (fullMass 3 0 0 0 0 4 3)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 0 0 0 0 4 3
  have hbrootf116 : 0 ≤ ev x brootf116 := by exact (trim_ok x (fullMass 0 1 2 0 3 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 1 2 0 3 2 2
  have hbrootf117 : 0 ≤ ev x brootf117 := by exact (trim_ok x (fullMass 0 0 0 2 1 3 4)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 0 0 2 1 3 4
  have hbrootf118 : 0 ≤ ev x brootf118 := by exact (trim_ok x (fullMass 1 2 0 0 3 4 0)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 2 0 0 3 4 0
  have hbrootf119 : 0 ≤ ev x brootf119 := by exact (trim_ok x (fullMass 3 2 0 1 0 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 2 0 1 0 3 1
  have hbrootf120 : 0 ≤ ev x brootf120 := by exact (trim_ok x (fullMass 2 2 0 1 1 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 2 0 1 1 3 1
  have hbrootf121 : 0 ≤ ev x brootf121 := by apply tri x 15 16 18; have h := H.triangle v3 v4 v5; exact h
  have hbrootf122 : 0 ≤ ev x brootf122 := by apply tri x 3 19 5; have h := H.triangle v4 v0 v6; rw [H.symm v4 v0] at h; exact h
  have hbrootf123 : 0 ≤ ev x brootf123 := by exact (trim_ok x (fullMass 1 0 2 1 2 0 4)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 0 2 1 2 0 4
  have hbrootf124 : 0 ≤ ev x brootf124 := by exact (trim_ok x (fullMass 3 0 0 3 0 4 0)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 0 0 3 0 4 0
  have hbrootf125 : 0 ≤ ev x brootf125 := by exact (trim_ok x (fullMass 0 3 1 2 0 2 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 3 1 2 0 2 1
  have hbrootf126 : 0 ≤ ev x brootf126 := by exact (trim_ok x (fullMass 2 1 0 2 1 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 1 0 2 1 3 1
  have hbrootf127 : 0 ≤ ev x brootf127 := by apply tri x 5 20 4; have h := H.triangle v6 v0 v5; rw [H.symm v6 v0, H.symm v6 v5] at h; exact h
  have hbrootf128 : 0 ≤ ev x brootf128 := by apply tri x 10 17 7; have h := H.triangle v6 v1 v3; rw [H.symm v6 v1, H.symm v6 v3] at h; exact h
  have hbrootf129 : 0 ≤ ev x brootf129 := by exact (trim_ok x (fullMass 3 0 0 3 0 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 0 0 3 0 2 2
  have hbrootf130 : 0 ≤ ev x brootf130 := by exact single x 1 (H.nn v0 v2)
  have hbrootf131 : 0 ≤ ev x brootf131 := by exact single x 13 (H.nn v2 v5)
  have hbrootf132 : 0 ≤ ev x brootf132 := by exact (trim_ok x (fullMass 3 1 1 1 0 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 3 1 1 1 0 2 2
  have hbrootf133 : 0 ≤ ev x brootf133 := by exact single x 15 (H.nn v3 v4)
  have hbrootf134 : 0 ≤ ev x brootf134 := by exact single x 18 (H.nn v4 v5)
  have hbrootf135 : 0 ≤ ev x brootf135 := by exact diff x 21 4 (H.diam v0 v5)
  have hbrootf136 : 0 ≤ ev x brootf136 := by exact diff x 21 12 (H.diam v2 v4)
  have hbrootf137 : 0 ≤ ev x brootf137 := by exact (trim_ok x (fullMass 1 1 1 2 1 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 1 1 2 1 2 2
  have hbrootf138 : 0 ≤ ev x brootf138 := by exact (trim_ok x (fullMass 0 2 0 0 2 4 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 2 0 0 2 4 2
  have hbrootf139 : 0 ≤ ev x brootf139 := by exact (trim_ok x (fullMass 2 0 1 2 1 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 2 0 1 2 1 3 1
  have hbrootf140 : 0 ≤ ev x brootf140 := by exact (trim_ok x (fullMass 1 1 0 1 2 3 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 1 0 1 2 3 2
  have hbrootf141 : 0 ≤ ev x brootf141 := by exact (trim_ok x (fullMass 0 1 1 1 3 3 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 0 1 1 1 3 3 1
  have hbrootf142 : 0 ≤ ev x brootf142 := by exact (trim_ok x (fullMass 4 0 0 0 1 4 1)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 4 0 0 0 1 4 1
  have hbrootf143 : 0 ≤ ev x brootf143 := by exact (trim_ok x (fullMass 1 1 2 1 0 2 2)).symm ▸ mass_coords H v0 v1 v2 v3 v4 v5 v6 1 1 2 1 0 2 2
  have hp13 : x 2 * x 8 ≤ x 0 * x 15 + x 3 * x 7 := by
    have h := H.pt v0 v3 v1 v4
    rw [H.symm v3 v1] at h
    exact h
  have hp26 : x 5 * x 8 ≤ x 0 * x 19 + x 3 * x 10 := by
    have h := H.pt v0 v6 v1 v4
    rw [H.symm v6 v4, H.symm v6 v1] at h
    exact h
  have hp29 : x 5 * x 9 ≤ x 0 * x 20 + x 4 * x 10 := by
    have h := H.pt v0 v6 v1 v5
    rw [H.symm v6 v5, H.symm v6 v1] at h
    exact h
  have hp31 : x 2 * x 12 ≤ x 1 * x 15 + x 3 * x 11 := by
    have h := H.pt v0 v3 v2 v4
    rw [H.symm v3 v2] at h
    exact h
  have hp41 : x 4 * x 12 ≤ x 1 * x 18 + x 3 * x 13 := by
    have h := H.pt v0 v5 v2 v4
    rw [H.symm v5 v4, H.symm v5 v2] at h
    exact h
  have hp46 : x 4 * x 14 ≤ x 1 * x 20 + x 5 * x 13 := by
    have h := H.pt v0 v5 v2 v6
    rw [H.symm v5 v2] at h
    exact h
  have hp76 : x 9 * x 14 ≤ x 6 * x 20 + x 10 * x 13 := by
    have h := H.pt v1 v5 v2 v6
    rw [H.symm v5 v2] at h
    exact h
  have hp82 : x 8 * x 17 ≤ x 7 * x 19 + x 10 * x 15 := by
    have h := H.pt v1 v4 v3 v6
    rw [H.symm v4 v3] at h
    exact h
  have hp85 : x 9 * x 17 ≤ x 7 * x 20 + x 10 * x 16 := by
    have h := H.pt v1 v5 v3 v6
    rw [H.symm v5 v3] at h
    exact h
  have hp91 : x 12 * x 16 ≤ x 11 * x 18 + x 13 * x 15 := by
    have h := H.pt v2 v4 v3 v5
    rw [H.symm v4 v3] at h
    exact h
  apply finish x s brootn brootrows brootcert (by decide) hz hs
  exact ⟨hp13,
    hp26,
    hp29,
    hp31,
    hp41,
    hp46,
    hp76,
    hp82,
    hp85,
    hp91,
    ⟨hbrootf0, hbrootf0⟩,
    ⟨hbrootf0, hbrootf1⟩,
    ⟨hbrootf0, hbrootf2⟩,
    ⟨hbrootf0, hbrootf3⟩,
    ⟨hbrootf0, hbrootf4⟩,
    ⟨hbrootf0, hbrootf5⟩,
    ⟨hbrootf0, hbrootf6⟩,
    ⟨hbrootf0, hbrootf7⟩,
    ⟨hbrootf0, hbrootf8⟩,
    ⟨hbrootf0, hbrootf9⟩,
    ⟨hbrootf5, hbrootf10⟩,
    ⟨hbrootf11, hbrootf12⟩,
    ⟨hbrootf12, hbrootf12⟩,
    ⟨hbrootf13, hbrootf14⟩,
    ⟨hbrootf15, hbrootf16⟩,
    ⟨hbrootf14, hbrootf17⟩,
    ⟨hbrootf12, hbrootf18⟩,
    ⟨hbrootf15, hbrootf9⟩,
    ⟨hbrootf13, hbrootf19⟩,
    ⟨hbrootf16, hbrootf20⟩,
    ⟨hbrootf12, hbrootf21⟩,
    ⟨hbrootf22, hbrootf10⟩,
    ⟨hbrootf23, hbrootf10⟩,
    ⟨hbrootf14, hbrootf6⟩,
    ⟨hbrootf16, hbrootf21⟩,
    ⟨hbrootf24, hbrootf12⟩,
    ⟨hbrootf25, hbrootf26⟩,
    ⟨hbrootf27, hbrootf28⟩,
    ⟨hbrootf29, hbrootf6⟩,
    ⟨hbrootf30, hbrootf28⟩,
    ⟨hbrootf31, hbrootf14⟩,
    ⟨hbrootf32, hbrootf15⟩,
    ⟨hbrootf33, hbrootf34⟩,
    ⟨hbrootf31, hbrootf35⟩,
    ⟨hbrootf13, hbrootf36⟩,
    ⟨hbrootf37, hbrootf36⟩,
    ⟨hbrootf38, hbrootf30⟩,
    ⟨hbrootf39, hbrootf16⟩,
    ⟨hbrootf40, hbrootf32⟩,
    ⟨hbrootf41, hbrootf34⟩,
    ⟨hbrootf42, hbrootf9⟩,
    ⟨hbrootf33, hbrootf43⟩,
    ⟨hbrootf44, hbrootf0⟩,
    ⟨hbrootf31, hbrootf45⟩,
    ⟨hbrootf46, hbrootf45⟩,
    ⟨hbrootf10, hbrootf47⟩,
    ⟨hbrootf48, hbrootf10⟩,
    ⟨hbrootf49, hbrootf12⟩,
    ⟨hbrootf50, hbrootf34⟩,
    ⟨hbrootf51, hbrootf23⟩,
    ⟨hbrootf32, hbrootf52⟩,
    ⟨hbrootf32, hbrootf20⟩,
    ⟨hbrootf53, hbrootf34⟩,
    ⟨hbrootf14, hbrootf10⟩,
    ⟨hbrootf54, hbrootf16⟩,
    ⟨hbrootf34, hbrootf55⟩,
    ⟨hbrootf32, hbrootf21⟩,
    ⟨hbrootf34, hbrootf56⟩,
    ⟨hbrootf34, hbrootf57⟩,
    ⟨hbrootf32, hbrootf58⟩,
    ⟨hbrootf59, hbrootf11⟩,
    ⟨hbrootf60, hbrootf21⟩,
    ⟨hbrootf42, hbrootf11⟩,
    ⟨hbrootf61, hbrootf36⟩,
    ⟨hbrootf62, hbrootf9⟩,
    ⟨hbrootf63, hbrootf38⟩,
    ⟨hbrootf13, hbrootf5⟩,
    ⟨hbrootf46, hbrootf11⟩,
    ⟨hbrootf32, hbrootf64⟩,
    ⟨hbrootf12, hbrootf65⟩,
    ⟨hbrootf36, hbrootf66⟩,
    ⟨hbrootf9, hbrootf67⟩,
    ⟨hbrootf12, hbrootf68⟩,
    ⟨hbrootf12, hbrootf26⟩,
    ⟨hbrootf69, hbrootf34⟩,
    ⟨hbrootf34, hbrootf70⟩,
    ⟨hbrootf71, hbrootf34⟩,
    ⟨hbrootf33, hbrootf72⟩,
    ⟨hbrootf73, hbrootf36⟩,
    ⟨hbrootf61, hbrootf12⟩,
    ⟨hbrootf74, hbrootf64⟩,
    ⟨hbrootf75, hbrootf6⟩,
    ⟨hbrootf76, hbrootf77⟩,
    ⟨hbrootf78, hbrootf79⟩,
    ⟨hbrootf80, hbrootf16⟩,
    ⟨hbrootf10, hbrootf68⟩,
    ⟨hbrootf46, hbrootf26⟩,
    ⟨hbrootf16, hbrootf64⟩,
    ⟨hbrootf11, hbrootf81⟩,
    ⟨hbrootf46, hbrootf38⟩,
    ⟨hbrootf30, hbrootf82⟩,
    ⟨hbrootf36, hbrootf39⟩,
    ⟨hbrootf19, hbrootf33⟩,
    ⟨hbrootf14, hbrootf83⟩,
    ⟨hbrootf0, hbrootf16⟩,
    ⟨hbrootf80, hbrootf32⟩,
    ⟨hbrootf84, hbrootf85⟩,
    ⟨hbrootf84, hbrootf86⟩,
    ⟨hbrootf74, hbrootf87⟩,
    ⟨hbrootf74, hbrootf88⟩,
    ⟨hbrootf89, hbrootf82⟩,
    ⟨hbrootf84, hbrootf90⟩,
    ⟨hbrootf84, hbrootf91⟩,
    ⟨hbrootf84, hbrootf92⟩,
    ⟨hbrootf84, hbrootf93⟩,
    ⟨hbrootf84, hbrootf94⟩,
    ⟨hbrootf72, hbrootf21⟩,
    ⟨hbrootf57, hbrootf67⟩,
    ⟨hbrootf32, hbrootf83⟩,
    ⟨hbrootf12, hbrootf87⟩,
    ⟨hbrootf46, hbrootf19⟩,
    ⟨hbrootf42, hbrootf16⟩,
    ⟨hbrootf11, hbrootf87⟩,
    ⟨hbrootf46, hbrootf47⟩,
    ⟨hbrootf31, hbrootf11⟩,
    ⟨hbrootf36, hbrootf4⟩,
    ⟨hbrootf0, hbrootf34⟩,
    ⟨hbrootf14, hbrootf95⟩,
    ⟨hbrootf32, hbrootf33⟩,
    ⟨hbrootf96, hbrootf36⟩,
    ⟨hbrootf30, hbrootf43⟩,
    ⟨hbrootf97, hbrootf14⟩,
    ⟨hbrootf6, hbrootf66⟩,
    ⟨hbrootf32, hbrootf4⟩,
    ⟨hbrootf98, hbrootf57⟩,
    ⟨hbrootf11, hbrootf67⟩,
    ⟨hbrootf99, hbrootf34⟩,
    ⟨hbrootf14, hbrootf23⟩,
    ⟨hbrootf54, hbrootf32⟩,
    ⟨hbrootf11, hbrootf70⟩,
    ⟨hbrootf14, hbrootf67⟩,
    ⟨hbrootf100, hbrootf0⟩,
    ⟨hbrootf101, hbrootf36⟩,
    ⟨hbrootf84, hbrootf102⟩,
    ⟨hbrootf103, hbrootf104⟩,
    ⟨hbrootf84, hbrootf105⟩,
    ⟨hbrootf1, hbrootf34⟩,
    ⟨hbrootf0, hbrootf14⟩,
    ⟨hbrootf0, hbrootf32⟩,
    ⟨hbrootf38, hbrootf33⟩,
    ⟨hbrootf16, hbrootf70⟩,
    ⟨hbrootf0, hbrootf36⟩,
    ⟨hbrootf36, hbrootf106⟩,
    ⟨hbrootf10, hbrootf107⟩,
    ⟨hbrootf108, hbrootf34⟩,
    ⟨hbrootf0, hbrootf109⟩,
    ⟨hbrootf34, hbrootf110⟩,
    ⟨hbrootf0, hbrootf46⟩,
    ⟨hbrootf84, hbrootf3⟩,
    ⟨hbrootf74, hbrootf99⟩,
    ⟨hbrootf111, hbrootf31⟩,
    ⟨hbrootf111, hbrootf97⟩,
    ⟨hbrootf79, hbrootf112⟩,
    ⟨hbrootf111, hbrootf113⟩,
    ⟨hbrootf114, hbrootf41⟩,
    ⟨hbrootf74, hbrootf80⟩,
    ⟨hbrootf115, hbrootf36⟩,
    ⟨hbrootf116, hbrootf19⟩,
    ⟨hbrootf117, hbrootf12⟩,
    ⟨hbrootf118, hbrootf16⟩,
    ⟨hbrootf119, hbrootf64⟩,
    ⟨hbrootf120, hbrootf121⟩,
    ⟨hbrootf103, hbrootf23⟩,
    ⟨hbrootf111, hbrootf122⟩,
    ⟨hbrootf74, hbrootf18⟩,
    ⟨hbrootf79, hbrootf2⟩,
    ⟨hbrootf123, hbrootf43⟩,
    ⟨hbrootf63, hbrootf82⟩,
    ⟨hbrootf124, hbrootf5⟩,
    ⟨hbrootf125, hbrootf10⟩,
    ⟨hbrootf126, hbrootf28⟩,
    ⟨hbrootf84, hbrootf127⟩,
    ⟨hbrootf126, hbrootf128⟩,
    ⟨hbrootf129, hbrootf57⟩,
    ⟨hbrootf84, hbrootf130⟩,
    ⟨hbrootf126, hbrootf77⟩,
    ⟨hbrootf63, hbrootf131⟩,
    ⟨hbrootf132, hbrootf133⟩,
    ⟨hbrootf84, hbrootf134⟩,
    ⟨hbrootf84, hbrootf135⟩,
    ⟨hbrootf84, hbrootf107⟩,
    ⟨hbrootf32, hbrootf10⟩,
    ⟨hbrootf9, hbrootf98⟩,
    ⟨hbrootf31, hbrootf34⟩,
    ⟨hbrootf12, hbrootf64⟩,
    ⟨hbrootf12, hbrootf53⟩,
    ⟨hbrootf34, hbrootf136⟩,
    ⟨hbrootf30, hbrootf57⟩,
    ⟨hbrootf79, hbrootf37⟩,
    ⟨hbrootf137, hbrootf97⟩,
    ⟨hbrootf138, hbrootf36⟩,
    ⟨hbrootf139, hbrootf19⟩,
    ⟨hbrootf140, hbrootf15⟩,
    ⟨hbrootf141, hbrootf11⟩,
    ⟨hbrootf142, hbrootf12⟩,
    ⟨hbrootf137, hbrootf60⟩,
    ⟨hbrootf143, hbrootf6⟩,
    ⟨hbrootf74, hbrootf109⟩, True.intro⟩
theorem ordered {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α) (ha0 : ρ v0 v6 ≤ ρ v0 v5) (ha1 : ρ v0 v6 ≤ ρ v3 v5) (ha2 : ρ v0 v6 ≤ ρ v3 v6)  : 3 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 25 * z := by
  by_contra! hs
  let x := coords ρ z v0 v1 v2 v3 v4 v5 v6
  have hsx : 0 < ev x s := by simp [x, s, ev, coords]; unfold edgeSum at hs; linarith only [hs]
  exact brootproof H hz v0 v1 v2 v3 v4 v5 v6 ha0 ha1 ha2 hsx
theorem stage0 {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α)   : 3 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 25 * z := by
  obtain ⟨m, hm, hmin⟩ := min_mem (ρ v0 v5) [ρ v0 v6, ρ v3 v5, ρ v3 v6]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · have hh := ordered H hz v0 v2 v1 v3 v4 v6 v5
      (by simpa only [hm] using (hmin (ρ v0 v6) (by simp)))
      (by simpa only [hm] using (hmin (ρ v3 v6) (by simp)))
      (by simpa only [hm] using (hmin (ρ v3 v5) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v6 v5] at hh
    linarith only [hh]
  · have hh := ordered H hz v0 v1 v2 v3 v4 v5 v6
      (by simpa only [hm] using (hmin (ρ v0 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v3 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v3 v6) (by simp)))
    unfold edgeSum at hh ⊢
    linarith only [hh]
  · have hh := ordered H hz v3 v2 v1 v0 v4 v6 v5
      (by simpa only [hm] using (hmin (ρ v3 v6) (by simp)))
      (by simpa only [hm] using (hmin (ρ v0 v6) (by simp)))
      (by simpa only [hm] using (hmin (ρ v0 v5) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v3 v0, H.symm v6 v5] at hh
    linarith only [hh]
  · have hh := ordered H hz v3 v1 v2 v0 v4 v5 v6
      (by simpa only [hm] using (hmin (ρ v3 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v0 v5) (by simp)))
      (by simpa only [hm] using (hmin (ρ v0 v6) (by simp)))
    unfold edgeSum at hh ⊢
    rw [H.symm v3 v0] at hh
    linarith only [hh]
theorem upper {α : Type} {ρ : α → α → ℝ} {z : ℝ} (H : Bounds ρ z) (hz : 0 < z) (v0 v1 v2 v3 v4 v5 v6 : α)   : 3 * edgeSum ρ v0 v1 v2 v3 v4 v5 v6 ≤ 25 * z := by
  exact stage0 H hz v0 v1 v2 v3 v4 v5 v6
#print axioms upper
end G.Case473
