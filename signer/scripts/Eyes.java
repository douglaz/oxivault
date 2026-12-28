import com.sparrowwallet.sparrow.io.bbqr.BBQRDecoder;
import com.google.zxing.BinaryBitmap;
import com.google.zxing.RGBLuminanceSource;
import com.google.zxing.common.HybridBinarizer;
import com.google.zxing.qrcode.QRCodeReader;
import java.io.*;
import java.net.*;
import java.nio.charset.StandardCharsets;
import java.util.*;
import java.util.concurrent.*;
import javafx.application.Platform;
import javafx.geometry.Bounds;
import javafx.scene.*;
import javafx.scene.control.*;
import javafx.scene.image.Image;
import javafx.scene.image.PixelFormat;
import javafx.scene.text.Text;
import javafx.stage.Window;

/**
 * Says where things are in the windows of a JavaFX program, for sparrow.py. It only looks: all clicks and
 * keys come from outside, as a user's would. Each connection asks one question:
 *
 *   find NAME      the middle and the text of a control with this "#id" or with this text
 *   find NAME|TEXT the same, but the one in the row of this other text
 *   dump           all texts that can be seen, for a person who has to find out what went wrong
 *   decode TEXT... the file in these QR codes, as Sparrow's own decoder has it
 *   picture PATH  the text from an address QR picture, as read by Sparrow's QR library
 */
public class Eyes {
    public static void premain(String port) throws Exception {
        ServerSocket server = new ServerSocket(Integer.parseInt(port), 9, InetAddress.getLoopbackAddress());
        Thread thread = new Thread(() -> {
            while(true) {
                try(Socket socket = server.accept()) {
                    byte[] question = socket.getInputStream().readAllBytes();
                    String answer = answer(new String(question, StandardCharsets.UTF_8));
                    socket.getOutputStream().write(answer.getBytes(StandardCharsets.UTF_8));
                } catch(IOException e) {
                    e.printStackTrace();
                }
            }
        });
        thread.setDaemon(true);
        thread.start();
    }

    static String answer(String question) {
        try {
            if(question.startsWith("picture ")) {
                var picture = new Image(new File(question.substring(8)).toURI().toString());
                int width = (int) picture.getWidth(), height = (int) picture.getHeight();
                int[] pixels = new int[width * height];
                picture.getPixelReader().getPixels(0, 0, width, height, PixelFormat.getIntArgbInstance(), pixels, 0, width);
                var source = new RGBLuminanceSource(width, height, pixels);
                return new QRCodeReader().decode(new BinaryBitmap(new HybridBinarizer(source))).getText();
            }
            if(question.startsWith("decode ")) {
                BBQRDecoder decoder = new BBQRDecoder();
                Arrays.stream(question.substring(7).split(" ")).forEach(decoder::receivePart);
                BBQRDecoder.Result result = decoder.getResult();
                return result.getPsbt() != null ? result.getPsbt().toBase64String() : result.toString();
            }
            FutureTask<String> look = new FutureTask<>(() -> look(question));
            Platform.runLater(look);
            return look.get(10, TimeUnit.SECONDS);
        } catch(Exception e) {
            return "";
        }
    }

    static String look(String question) {
        List<Node> nodes = new ArrayList<>();
        // The newest window first.
        for(Window window : new ArrayList<>(Window.getWindows()).reversed()) {
            if(window.isShowing() && window.getScene() != null) {
                collect(window.getScene().getRoot(), nodes);
            }
        }
        String[] wanted = question.replaceFirst("find ", "").split("\\|");
        double row = wanted.length == 1 ? 0 : nodes.stream().filter(node -> text(node).equals(wanted[1]))
                .mapToDouble(Eyes::height).findFirst().orElse(-1);
        String nearest = "";
        double distance = Double.MAX_VALUE;
        StringBuilder all = new StringBuilder();
        for(Node node : nodes) {
            String name = "#" + node.getId(), text = text(node);
            Bounds bounds = node.localToScreen(node.getBoundsInLocal());
            String line = String.format("%.0f %.0f %s", bounds.getCenterX(), bounds.getCenterY(), text);
            if(question.equals("dump")) {
                if(!text.isEmpty()) {
                    all.append(line).append("  ").append(name).append('\n');
                }
            } else if(!node.isDisabled() && (wanted[0].equals(name) || wanted[0].equals(text)) && row >= 0) {
                if(wanted.length == 1) {
                    return line;
                }
                if(Math.abs(height(node) - row) < distance) {
                    distance = Math.abs(height(node) - row);
                    nearest = line;
                }
            }
        }
        return nearest + all;
    }

    static double height(Node node) {
        return node.localToScreen(node.getBoundsInLocal()).getCenterY();
    }

    static void collect(Node node, List<Node> nodes) {
        if(node.isVisible()) {
            nodes.add(node);
            if(node instanceof Parent parent) {
                parent.getChildrenUnmodifiable().forEach(child -> collect(child, nodes));
            }
        }
    }

    static String text(Node node) {
        String text = switch(node) {
            case Labeled labeled -> labeled.getText();
            case TextInputControl input -> input.getText();
            case Text letters -> letters.getText();
            default -> "";
        };
        return text == null ? "" : text.replace('\n', ' ');
    }
}
